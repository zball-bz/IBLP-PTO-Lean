import ZThree.DoubleGrade

/-! Any single true existential instance can be witnessed in
the smaller family region, uniformly over its input parameters.
The universal case captures a counterexample. -/
namespace GapStudy.ThreeSort.Double
open Function Local Local.Obj Local.Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {r n j : ℕ} {P Q : Obj D → Prop} {a b t x y : Obj D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}
namespace Frame
variable (A : Frame W) {s : X → Fields D}

def Matches (τ : Input D X) (s : X → Fields D) (p : Front) (t : Obj D) :=
  ∀ x, WithinSet t τ x → (A.localRead t (s x) p ↔ A.fullRead (s x) p)

theorem accurate (w : Prepared W (r+1) K) (p : Front) (d : small (r+1) p)
    (k : Packs τ) (e : Fields.Given W τ s) :
    Require W K (r+1) (A.Matches τ s p) := by
  induction p generalizing X with
  | leaf p => exact (Require.trivial _ _ _).weaken fun _ _ _ _ _ => Iff.rfl
  | bind β p ih =>
    have ext := (e.pull (Subst.fst W τ)).top (Mark.snd W τ)
    have y := ih d.tail k.up ext
    have h := A.full_grade w.schemas p β (r+1) le_rfl (small_bound d).2 ext
    have g := w.schemas.rules _ le_rfl
    have a := sub_plain (Mark.snd W τ) (Mark.const A.power.1)
    cases β with
    | false =>
      let R := fun x z => Sub z A.set ∧ A.fullRead ((s x).top z) p
      have b := k.existential (P:=R) w (g.both (a.grade _ _) h)
      refine (b.and w.toWorking y).weaken ?_
      rintro t j ⟨m,l⟩ x q
      constructor
      · rintro ⟨z,p,v,h⟩
        exact ⟨z,Scope.down j.has p,v,(l _ (q.bind p)).mp h⟩
      intro v
      obtain ⟨z,p,u,h⟩ := m x q v
      exact ⟨z,p,u,(l _ (q.bind p)).mpr h⟩
    | true =>
      let R := fun x z => Sub z A.set ∧ ¬A.fullRead ((s x).top z) p
      have b := k.existential (P:=R) w (g.both (a.grade _ _) h.neg)
      refine (b.and w.toWorking y).weaken ?_
      rintro t j ⟨m,l⟩ x q
      constructor
      · intro f z v h
        by_contra no
        obtain ⟨z,p,u,y⟩ := m x q ⟨z,v,h,no⟩
        exact y ((l _ (q.bind p)).mp (f z p u))
      exact fun u z v h => (l _ (q.bind v)).mpr (u _ (Scope.down j.has v) h)

end Frame
#print axioms Frame.accurate
end GapStudy.ThreeSort.Double
