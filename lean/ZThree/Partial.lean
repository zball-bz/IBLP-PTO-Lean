import ZThree.Decision

/-!
The union of all successful computations of a positive partial
operation, at the exact level of its existential formula. A failed
input never needs a value or a certificate of failure. Agreement
uses the canonical order of the input objects.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a g h i x y : Obj D} {r : ℕ} {Q : Obj D → Obj D → Obj D → Prop}

def PriorAgreement (i g h : Obj D) :=
  ∀ j, before j i → ∀ x y, At g j x → At h j y → x=y

structure PositiveOp (W : Scope D) (r : ℕ) (a : Obj D)
    (Q : Obj D → Obj D → Obj D → Prop) : Prop where
  dom : W.has a
  test : ∀ ⦃X : Type⦄ ⦃τ : Input D X⦄ ⦃g x y⦄, Mark W τ g → Mark W τ x → Mark W τ y →
    Grade W false r τ (fun w => Q (g w) (x w) (y w))
  persists : ∀ ⦃g h i x⦄, Sub g h → Q g i x → Q h i x
  agree : ∀ ⦃g h i x y⦄, W.has g → W.has h → mem i a → W.has x → W.has y →
    PriorAgreement i g h → Q g i x → Q h i y → x=y

def ValidRows (a : Obj D) (Q : Obj D → Obj D → Obj D → Prop) (g : Obj D) :=
  ∀ i, before i g → ∀ x, before x g → At g i x → mem i a ∧ Q g i x

theorem ValidRows.read (d : ValidRows a Q g) (e : At g i x) : mem i a ∧ Q g i x :=
  d i e.bounds.1 _ e.bounds.2 e

namespace PositiveOp

theorem compatible (u : PositiveOp W r a Q) (v : W.has g) (w : W.has h)
    (s : ValidRows a Q g) (t : ValidRows a Q h) (m : At g i x) (n : At h i y) : x=y := by
  refine (well_before u.dom).simple u.dom (agree_test v w) ?_
    i (s.read m).1 x m.bounds.2 y n.bounds.2 m n
  intro j l ih p _ q _ b c
  refine u.agree v w l (b.right v) (c.right w) ?_ (s.read b).2 (t.read c).2
  intro z h r t b c
  exact ih _ (s.read b).1 h _ b.bounds.2 _ c.bounds.2 b c

theorem valid_test (u : PositiveOp W r a Q) (s : Rules W r)
    {X : Type} {τ : Input D X} {f : X → Obj D} (m : Mark W τ f) :
    Grade W false r τ (fun w => ValidRows a Q (f w)) := by
  refine s.forallPart true m ?_
  intro Y υ π n i k
  refine s.forallPart true (n.pull m) ?_
  intro Z κ ρ h y l
  have p := (n.trans h).pull m
  have i' := h.pull k
  have v := (Plain.entry p i' l).neg
  exact (s.either (v.grade _ _) (s.both ((Plain.mem i' (Mark.const u.dom)).grade _ _)
    (u.test p i' l))).congr fun _ _ => by tauto

theorem merge (u : PositiveOp W r a Q) {b : Obj D}
    (d : ∀ f, mem f b → ValidRows a Q f) : ValidRows a Q (union b) := by
  intro i _ x _ m
  obtain ⟨f,t,e⟩ := (mem_union _ _).mp m
  obtain ⟨p,v⟩ := (d _ t).read e
  exact ⟨p,u.persists (fun _ p => (mem_union _ _).mpr ⟨_,t,p⟩) v⟩

theorem add (u : PositiveOp W r a Q) (d : ValidRows a Q g)
    (m : mem i a) (p : Q g i x) : ValidRows a Q (adj g (pair i x)) := by
  have l : Sub g (adj g (pair i x)) := fun _ e => (mem_adj _ _ _).mpr (.inl e)
  intro j _ y _ q
  rcases entry_adj.mp q with w|⟨rfl,rfl⟩
  · exact ⟨(d.read w).1,u.persists l (d.read w).2⟩
  exact ⟨m,u.persists l p⟩

theorem master (u : PositiveOp W (r+1) a Q) (s : Schemas W (r+1)) :
    ∃ g, W.has g ∧ ValidRows a Q g ∧
      ∀ i, mem i a → ∀ x, W.has x → Q g i x → At g i x := by
  let p := s.rules (r+1) (Nat.le_refl _)
  let R := fun i h => ValidRows a Q h ∧ HasRow h i
  have d : Grade W false (r+1) (TwoArgs D) (fun w => R w.1 w.2) :=
    p.both (u.valid_test p (Mark.right W)) ((row_plain (Mark.right W) (Mark.left W)).grade _ _)
  obtain ⟨b,t,k⟩ := s.sigma r (by omega) (R:=R) d u.dom
  obtain ⟨c,h,l⟩ := p.sep (u.valid_test p (Mark.id W)) t
  have v := u.merge (b:=c) (fun _ m => ((l _).mp m).2)
  have w := Scope.union h
  refine ⟨_,w,v,?_⟩
  intro i m x a e
  have q := u.add v m e
  have g := Scope.adj w (Scope.pair (Scope.down u.dom m) a)
  have z : At (adj (union c) (pair i x)) i x := entry_adj.mpr (.inr ⟨rfl,rfl⟩)
  obtain ⟨f,j,y,_,_,n⟩ := k _ m ⟨_,g,q,z.row⟩
  have r := u.compatible g (Scope.down t j) q y z n
  exact r.symm ▸ n.merge ((l _).mpr ⟨j,y⟩)

end PositiveOp
#print axioms PositiveOp.master
end GapStudy.ThreeSort.Local.Obj
