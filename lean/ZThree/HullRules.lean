import ZThree.MapInduction

/-!
Closure rules on an existing object. A rule is allowed many
outputs. A binary operation with at most one output is one source
of rules; a finite list of rules is another.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a b c μ t : Obj D} {R P : Obj D → Obj D → Obj D → Prop} {r : ℕ}

def LocalTriple (W : Scope D) (R : Obj D → Obj D → Obj D → Prop) :=
  ∀ ⦃X : Type⦄ ⦃τ : Input D X⦄ ⦃x y z⦄, Mark W τ x → Mark W τ y → Mark W τ z →
    Plain W τ (fun w => R (x w) (y w) (z w))

theorem LocalTriple.test (d : LocalTriple W R) : Triple W R :=
  fun x y z => (d x y z).fast

def Outputs (a : Obj D) (R : Obj D → Obj D → Obj D → Prop) (t z : Obj D) :=
  mem z a ∧ ∃ x, mem x t ∧ ∃ y, mem y t ∧ R x y z

def Closed (a : Obj D) (R : Obj D → Obj D → Obj D → Prop) (t : Obj D) :=
  ∀ x, mem x t → ∀ y, mem y t → ∀ z, mem z a → R x y z → mem z t

theorem output_test (u : W.has a) (d : LocalTriple W R) {X : Type} {τ : Input D X}
    {t z : X → Obj D} (p : Mark W τ t) (q : Mark W τ z) :
    Plain W τ (fun w => Outputs a R (t w) (z w)) := by
  refine (Plain.mem q (Mark.const u)).and (Plain.existsPart false p ?_)
  intro Y υ π m x h
  refine Plain.existsPart false (m.pull p) ?_
  intro Z κ ρ n y k
  exact d (n.pull h) k ((m.trans n).pull q)

structure Rule (W : Scope D) (a μ : Obj D) (R : Obj D → Obj D → Obj D → Prop) : Prop where
  low : LocalTriple W R
  size : ∀ t, W.has t → Sub t a → Covers W μ t → ∃ b, W.has b ∧ Covers W μ b ∧
    ∀ z, Outputs a R t z → mem z b

theorem Rule.function (p : Pairable W μ) (u : W.has a) (d : LocalTriple W R)
    (t : ∀ x, mem x a → ∀ y, mem y a → ∀ z v, mem z a → mem v a → R x y z → R x y v → z=v) :
    Rule W a μ R := by
  refine ⟨d,?_⟩
  intro c h s e
  have q : Predicate W (Outputs a R c) := fun z =>
    (output_test u d (Mark.const h) z).fast
  obtain ⟨b,v,k⟩ := q.sep u
  refine ⟨b,v,?_,fun _ o => (k _).mpr ⟨o.1,o⟩⟩
  let G := fun i z => ∃ x, mem x c ∧ ∃ y, mem y c ∧ i=pair x y ∧ R x y z
  have g : Link W G := by
    intro X τ i z l f
    refine exMember (Mark.const h) ?_
    intro Y υ π m x r
    refine exMember (Mark.const h) ?_
    intro Z κ ρ n y w
    let a := m.trans n
    exact ((a.mark l).pair (n.mark r) w).and (d.test (n.mark r) w (a.mark f))
  refine CoveredOfImage g p.1 (Scope.product h h) v (product_cover p h h e e) ?_ ?_
  · intro z m
    obtain ⟨_,_,x,j,y,l,b⟩ := (k _).mp m
    exact ⟨_,(pair_mem_product _ _ _ _).mpr ⟨j,l⟩,_,j,_,l,rfl,b⟩
  rintro _ _ z m w n ⟨x,i,y,j,rfl,g⟩ ⟨x',_,y',_,r,h⟩
  obtain ⟨rfl,rfl⟩ := pair_injective r
  exact t _ (s _ i) _ (s _ j) _ _ ((k _).mp m).1 ((k _).mp n).1 g h

theorem Rule.or (p : Rule W a μ R) (q : Rule W a μ P)
    (m : Pairable W μ) (n : TwoIndices μ) (s : Schemas W (r+1)) :
    Rule W a μ (fun x y z => R x y z ∨ P x y z) := by
  refine ⟨fun _ _ _ _ _ x y z => (p.low x y z).or (q.low x y z),?_⟩
  intro t h u k
  obtain ⟨b,v,f,w⟩ := p.size t h u k
  obtain ⟨c,l,g,e⟩ := q.size t h u k
  refine ⟨_,Scope.union (Scope.dbl v l),covers_union_two n m s v l f g,?_⟩
  rintro z ⟨i,x,a,y,b,p|p⟩
  · exact subset_union.mpr (.inl (w _ ⟨i,x,a,y,b,p⟩))
  exact subset_union.mpr (.inr (e _ ⟨i,x,a,y,b,p⟩))

#print axioms Rule.function
#print axioms Rule.or
end GapStudy.ThreeSort.Local.Obj
