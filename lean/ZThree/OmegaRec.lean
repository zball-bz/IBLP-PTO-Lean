import ZThree.NaturalOrder

/-! Recursion for a total, single-valued existential operation along
the natural numbers. The full graph is an object of the scope, and
the recursion law holds even at nonstandard indices. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {Q : Obj D → Obj D → Obj D → Prop} {a : Obj D} {r : ℕ}

structure Operation (W : Scope D) (Q : Obj D → Obj D → Obj D → Prop) : Prop where
  test : ∀ ⦃X : Type⦄ ⦃τ : Input D X⦄ ⦃i x y⦄, Mark W τ i → Mark W τ x → Mark W τ y →
    Grade W false 1 τ (fun w => Q (i w) (x w) (y w))
  total : ∀ i x, Here i → W.has x → ∃ y, W.has y ∧ Q i x y
  unique : ∀ i x y z, Here i → W.has x → W.has y → W.has z → Q i x y → Q i x z → y=z

def Succession (Q : Obj D → Obj D → Obj D → Prop) (a g i y : Obj D) :=
  (i=natObj D D.B.zero ∧ y=a) ∨
    ∃ j, Here j ∧ Prev j i ∧ ∃ x, before x g ∧ First (At g j) x ∧ Q j x y

namespace Operation
variable (p : Operation W Q) (n : Numerical W) (l : W.has a)

include p n l in
theorem step (s : Rules W 1) {X : Type} {τ : Input D X} {f i y : X → Obj D}
    (g : Mark W τ f) (t : Mark W τ i) (u : Mark W τ y) :
    Grade W false 1 τ (fun x => Succession Q a (f x) (i x) (y x)) := by
  refine s.either (((Plain.eq t (Mark.const n.zero)).and (Plain.eq u (Mark.const l))).grade _ _)
    (s.existsPart false (Mark.const n.omega) ?_)
  intro Y υ π m j k
  refine s.both ((prev_low k (m.pull t)).grade _ _) (s.existsPart true (m.pull g) ?_)
  intro Z κ ρ v x h
  let e := m.trans v
  exact s.both ((first_row_def (e.pull g) (v.pull k) h).grade _ _) (p.test (v.pull k) h (e.pull u))

include p n l in
theorem equations (s : Rules W 1) : Equations W (omegaObj D) Prev (Succession Q a) := by
  refine ⟨n.omega,prev_low,prev_well n,fun _ _ _ _ _ => p.step n l s,?_,?_,?_⟩
  · intro g h i y _ _ _ _ e
    refine or_congr Iff.rfl (exists_congr fun j => and_congr_right fun m =>
      and_congr_right fun l => exists_congr fun x => ?_)
    have q : At g j=At h j := funext fun _ => propext (e _ m l _)
    rw [q]
    exact ⟨fun ⟨_,t,u⟩ => ⟨t.1.bounds.2,t,u⟩,
      fun ⟨_,t,u⟩ => ⟨(q.symm ▸ t.1 : At g j x).bounds.2,t,u⟩⟩
  · rintro g i y z v _ d f (⟨h₀,e₀⟩|⟨j,m,l,x,_,b,h⟩)
      (⟨h₁,e₁⟩|⟨k,t,q,u,_,w,r⟩)
    · exact e₀.trans e₁.symm
    · exact (prev_zero _ _ (h₀ ▸ q)).elim
    · exact (prev_zero _ _ (h₁ ▸ l)).elim
    obtain rfl := prev_unique m t l q
    obtain rfl := b.unique w
    exact p.unique _ _ _ _ m (b.1.right v) d f h r
  intro g i v _ m d
  obtain ⟨j,rfl⟩ := (numbers _).mp m
  rcases D.B.ar.pred j with rfl|⟨k,rfl⟩
  · exact ⟨a,l,.inl ⟨rfl,rfl⟩⟩
  have t := nat_mem D k
  have q := prev_next D k
  obtain ⟨x,h,u⟩ := row_first v (Scope.down n.omega t) (d _ t q)
  obtain ⟨y,b,w⟩ := p.total _ _ t (u.1.right v)
  exact ⟨_,b,.inr ⟨_,t,q,_,h,u,w⟩⟩

include p n l in
theorem iterate (s : Schemas W (r+1)) : ∃ f, SetMap W (omegaObj D) f ∧
    f (natObj D D.B.zero)=a ∧
    ∀ i, Q (natObj D i) (f (natObj D i)) (f (natObj D (D.B.succ i))) := by
  have e := p.equations n l (s.rules 1 (by omega))
  obtain ⟨g,v,h,k⟩ := e.solve s
  obtain ⟨f,m,t⟩ := realize_map v k (fun _ _ l => (h.read l).1)
    (fun _ _ _ r s => e.agree v v h h r s)
  have q (i) := (h.read ((t _ _).mpr ⟨nat_mem D i,rfl⟩)).2.2
  refine ⟨f,m,?_,?_⟩
  · rcases q D.B.zero with w|⟨_,_,l,_⟩
    · exact w.2
    exact (prev_zero _ _ l).elim
  intro i
  rcases q (D.B.succ i) with ⟨b,_⟩|⟨y,a,l,z,_,u,w⟩
  · exact (D.B.ar.succ_ne _ (nat_inj D b)).elim
  obtain rfl := prev_unique a (nat_mem _ i) l (prev_next _ _)
  exact ((t _ _).mp u.1).2.symm ▸ w

end Operation
#print axioms Operation.iterate
end GapStudy.ThreeSort.Local.Obj
