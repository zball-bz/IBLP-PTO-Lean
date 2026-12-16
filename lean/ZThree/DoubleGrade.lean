import ZThree.DoubleEvaluation

/-! A block of family quantifiers costs exactly one unbounded
block on the working scope. The guard for a family is bounded
because the set of reals is already present. -/
namespace GapStudy.ThreeSort.Double
open Function Local Local.Obj Local.Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {r n j : ℕ} {P Q : Obj D → Prop} {a b t x y : Obj D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}
variable {β γ : Bool} {p : Front}

theorem own_cost (d : blocks β (.bind γ p : Front).signs ≤ j) :
    0<j ∧ blocks γ p.signs ≤ j := by
  have h : blocks γ (.bind γ p : Front).signs ≤ j := by
    by_cases e : β=γ
    · exact e ▸ d
    have m : β=(!γ) := by cases β <;> cases γ <;> simp_all
    rw [m,other_cost] at d
    omega
  rw [same_cost] at h
  omega

theorem small_bound (d : small j (.bind β p)) : 0<j ∧ blocks β p.signs ≤ j :=
  d.elim (fun h => own_cost h) (fun h => own_cost h)

namespace Frame
variable (A : Frame W) {s : X → Fields D}

theorem grade_bind (d : Schemas W r) (l : j+1 ≤ r)
    (i : Grade W β (j+1) (extra τ) (fun u => A.fullRead ((s u.1).top u.2) p)) :
    Grade W β (j+1) τ (fun x => A.fullRead (s x) (.bind β p)) := by
  have u := d.rules j (by omega)
  have v := d.rules (j+1) l
  have z := sub_plain (Mark.snd W τ) (Mark.const A.power.1)
  cases β with
  | false =>
    exact u.unbound (R:=fun x y => Sub y A.set ∧ A.fullRead ((s x).top y) p)
      (v.both (z.grade _ _) i)
  | true =>
    exact u.all_unbound (R:=fun x y => Sub y A.set → A.fullRead ((s x).top y) p)
      ((v.either (z.neg.grade _ _) i).congr fun _ _ => by tauto)

theorem full_grade (d : Schemas W r) (p : Front) (b : Bool) (n : ℕ) (l : n≤r)
    (c : blocks b p.signs≤n) (e : Fields.Given W τ s) :
    Grade W b n τ (fun w => A.fullRead (s w) p) := by
  induction p generalizing X n b with
  | leaf p => exact (A.value_plain p e).grade _ _
  | bind β p ih =>
    have sub : ∀ j, j+1≤r → blocks β p.signs≤j+1 →
        Grade W β (j+1) τ (fun w => A.fullRead (s w) (.bind β p)) := by
      intro j h t
      exact A.grade_bind d h (ih _ _ h t ((e.pull (Subst.fst W τ)).top (Mark.snd W τ)))
    by_cases u : b=β
    · subst b
      have z := own_cost c
      cases n with
      | zero => omega
      | succ j => exact sub j l z.2
    have v : b=(!β) := by cases b <;> cases β <;> simp_all
    rw [v,other_cost,same_cost] at c
    obtain ⟨j,a⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    obtain ⟨i,t⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    rw [v,a,t]
    exact (sub i (by omega) (by omega)).turn

end Frame
#print axioms Frame.full_grade
end GapStudy.ThreeSort.Double
