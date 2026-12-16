import PanelA.Order

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section
theorem associative (A : World) : ∀ a b c : A.N, a+b+c=a+(b+c) := by
  apply transfer (P:=fun A => ∀ a b c : A.N, a+b+c=a+(b+c))
  · num_form
  simp only [↓add_std]
  exact Nat.add_assoc

theorem unit_left (A : World) : ∀ a : A.N, 0+a=a := by
  apply transfer (P:=fun A => ∀ a : A.N, 0+a=a)
  · num_form
  simp only [↓add_std]
  exact Nat.zero_add

theorem unit_right (A : World) : ∀ a : A.N, a+0=a := by
  apply transfer (P:=fun A => ∀ a : A.N, a+0=a)
  · num_form
  simp only [↓add_std]
  exact Nat.add_zero

theorem translate_order (A : World) : ∀ a b : A.N, a≤b → ∀ c, a+c≤b+c := by
  apply transfer (P:=fun A => ∀ a b : A.N, a≤b → ∀ c, a+c≤b+c)
  · num_form
  simp only [↓le_std,↓add_std]
  exact fun _ _ h c => Nat.add_le_add_right h c

theorem reflect_order (A : World) : ∀ a b c : A.N, a+b≤a+c → b≤c := by
  apply transfer (P:=fun A => ∀ a b c : A.N, a+b≤a+c → b≤c)
  · num_form
  simp only [↓le_std,↓add_std]
  exact fun _ _ _ => Nat.le_of_add_le_add_left

theorem add_extra (A : World) : ∀ a b : A.N, a≤b → ∃ c, b=a+c := by
  apply transfer (P:=fun A => ∀ a b : A.N, a≤b → ∃ c, b=a+c)
  · num_form
  simp only [↓le_std,↓add_std]
  exact fun _ _ => Nat.exists_eq_add_of_le

theorem add_left_more (A : World) : ∀ a b : A.N, a≤b+a := by
  apply transfer (P:=fun A => ∀ a b : A.N, a≤b+a)
  · num_form
  simp only [↓le_std,↓add_std]
  exact Nat.le_add_left

theorem add_right_more (A : World) : ∀ a b : A.N, a≤a+b := by
  apply transfer (P:=fun A => ∀ a b : A.N, a≤a+b)
  · num_form
  simp only [↓le_std,↓add_std]
  exact Nat.le_add_right

theorem subtract_le (A : World) : ∀ a b c : A.N, a-b≤c ↔ a≤c+b := by
  apply transfer (P:=fun A => ∀ a b c : A.N, a-b≤c ↔ a≤c+b)
  · num_form
  simp only [↓le_std,↓add_std,↓sub_std]
  exact fun _ _ _ => Nat.sub_le_iff_le_add

scoped instance numSum (A : World) : AddCommMonoid A.N where
  add := addition A
  zero := A.raw.zero
  add_assoc := associative A
  zero_add := unit_left A
  add_zero := unit_right A
  add_comm := Arith.add_comm A
  nsmul := nsmulRec

scoped instance numCancel (A : World) : IsOrderedCancelAddMonoid A.N where
  add_le_add_left := translate_order A
  le_of_add_le_add_left := reflect_order A

scoped instance numCanon (A : World) : CanonicallyOrderedAdd A.N where
  exists_add_of_le := fun {a b} h => add_extra A a b h
  le_add_self := add_left_more A
  le_self_add := add_right_more A

scoped instance numOrderedSub (A : World) : OrderedSub A.N := ⟨subtract_le A⟩

theorem succ_le {A : World} {x y : A.N} : x+1≤y ↔ x<y := by
  rw [add_one,next_le]

theorem lt_succ {A : World} {x y : A.N} : x<y+1 ↔ x≤y := by
  rw [add_one,lt_next]

#print axioms numSum
#print axioms numCancel
#print axioms numCanon
#print axioms numOrderedSub

end
end GapStudy.ThreeSort.Local.Arith.Moves
