import PanelA.Syntax

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section
theorem reflexive (A : World) : ∀ x : A.N, x≤x := by
  apply transfer (P:=fun A => ∀ x : A.N, x≤x)
  · num_form
  simpa only [↓le_std] using (fun x : ℕ => le_refl x)

theorem transitive (A : World) : ∀ x y z : A.N, x≤y → y≤z → x≤z := by
  apply transfer (P:=fun A => ∀ x y z : A.N, x≤y → y≤z → x≤z)
  · num_form
  simp only [↓le_std]
  exact fun _ _ _ => Nat.le_trans

theorem antisym (A : World) : ∀ x y : A.N, x≤y → y≤x → x=y := by
  apply transfer (P:=fun A => ∀ x y : A.N, x≤y → y≤x → x=y)
  · num_form
  simp only [↓le_std]
  exact fun _ _ => Nat.le_antisymm

theorem totality (A : World) : ∀ x y : A.N, x≤y ∨ y≤x := by
  apply transfer (P:=fun A => ∀ x y : A.N, x≤y ∨ y≤x)
  · num_form
  simp only [↓le_std]
  exact Nat.le_total

theorem strict_ord (A : World) : ∀ x y : A.N, x<y ↔ x≤y ∧ ¬y≤x := by
  apply transfer (P:=fun A => ∀ x y : A.N, x<y ↔ x≤y ∧ ¬y≤x)
  · num_form
  simp only [↓le_std,↓lt_std]
  exact fun _ _ => lt_iff_le_not_ge

theorem zero_bound (A : World) : ∀ x : A.N, 0≤x := by
  apply transfer (P:=fun A => ∀ x : A.N, 0≤x)
  · num_form
  simp only [↓le_std]
  exact Nat.zero_le

theorem next_le (A : World) : ∀ x y : A.N, A.raw.S x ≤ y ↔ x<y := by
  apply transfer (P:=fun A => ∀ x y : A.N, A.raw.S x ≤ y ↔ x<y)
  · num_form
  simp only [↓le_std,↓lt_std]
  exact fun _ _ => Iff.rfl

theorem lt_next (A : World) : ∀ x y : A.N, x < A.raw.S y ↔ x≤y := by
  apply transfer (P:=fun A => ∀ x y : A.N, x < A.raw.S y ↔ x≤y)
  · num_form
  simp only [↓le_std,↓lt_std]
  exact fun _ _ => Nat.lt_succ_iff

theorem pos_one (A : World) : (0:A.N)<1 := by
  apply transfer (P:=fun A => (0:A.N)<1)
  · num_form
  rw [lt_std];exact Nat.zero_lt_one

theorem pred_exists (A : World) : ∀ x : A.N, x≠0 → ∃ y, x=A.raw.S y := by
  apply transfer (P:=fun A => ∀ x : A.N, x≠0 → ∃ y, x=A.raw.S y)
  · num_form
  exact fun _ => Nat.exists_eq_succ_of_ne_zero

open scoped Classical in
scoped instance numOrder (A : World) : LinearOrder A.N where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl := reflexive A
  le_trans := transitive A
  le_antisymm := antisym A
  lt_iff_le_not_ge := strict_ord A
  le_total := totality A
  toDecidableLE := Classical.decRel _

scoped instance numBot (A : World) : OrderBot A.N where
  bot := 0
  bot_le := zero_bound A

theorem zero_or_next {A : World} (x : A.N) : x=0 ∨ ∃ y, x=A.raw.S y :=
  or_iff_not_imp_left.mpr (pred_exists A x)

theorem succ_gt {A : World} (x : A.N) : x<A.raw.S x := (lt_next A x x).mpr le_rfl

#print axioms numOrder

end
end GapStudy.ThreeSort.Local.Arith.Moves
