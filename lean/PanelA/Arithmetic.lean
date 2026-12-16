import PanelA.Sum

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section
theorem mult_assoc (A : World) : ∀ a b c : A.N, a*b*c=a*(b*c) := by
  apply transfer (P:=fun A => ∀ a b c : A.N, a*b*c=a*(b*c))
  · num_form
  simp only [↓mul_std]
  exact Nat.mul_assoc

theorem mult_comm (A : World) : ∀ a b : A.N, a*b=b*a := by
  apply transfer (P:=fun A => ∀ a b : A.N, a*b=b*a)
  · num_form
  simp only [↓mul_std]
  exact Nat.mul_comm

theorem mult_one (A : World) : ∀ a : A.N, a*1=a := by
  apply transfer (P:=fun A => ∀ a : A.N, a*1=a)
  · num_form
  simp only [↓mul_std]
  exact Nat.mul_one

theorem one_mult (A : World) : ∀ a : A.N, 1*a=a := by
  apply transfer (P:=fun A => ∀ a : A.N, 1*a=a)
  · num_form
  simp only [↓mul_std]
  exact Nat.one_mul

theorem mult_zero (A : World) : ∀ a : A.N, a*0=0 := by
  apply transfer (P:=fun A => ∀ a : A.N, a*0=0)
  · num_form
  simp only [↓mul_std]
  exact Nat.mul_zero

theorem zero_mult (A : World) : ∀ a : A.N, 0*a=0 := by
  apply transfer (P:=fun A => ∀ a : A.N, 0*a=0)
  · num_form
  simp only [↓mul_std]
  exact Nat.zero_mul

theorem distribute_one (A : World) : ∀ a b c : A.N, a*(b+c)=a*b+a*c := by
  apply transfer (P:=fun A => ∀ a b c : A.N, a*(b+c)=a*b+a*c)
  · num_form
  simp only [↓add_std,↓mul_std]
  exact Nat.mul_add

theorem distribute_two (A : World) : ∀ a b c : A.N, (a+b)*c=a*c+b*c := by
  apply transfer (P:=fun A => ∀ a b c : A.N, (a+b)*c=a*c+b*c)
  · num_form
  simp only [↓add_std,↓mul_std]
  exact Nat.add_mul

theorem mult_lt (A : World) : ∀ a : A.N, 0<a → ∀ b c : A.N, b<c → a*b<a*c := by
  apply transfer (P:=fun A => ∀ a : A.N, 0<a → ∀ b c : A.N, b<c → a*b<a*c)
  · num_form
  simp only [↓lt_std,↓mul_std]
  exact fun _ e _ _ h => Nat.mul_lt_mul_of_pos_left h e

scoped instance numSemiring (A : World) : CommSemiring A.N where
  __ := numSum A
  one := A.raw.S A.raw.zero
  mul := multiply A
  mul_assoc := mult_assoc A
  mul_comm := mult_comm A
  mul_one := mult_one A
  one_mul := one_mult A
  mul_zero := mult_zero A
  zero_mul := zero_mult A
  left_distrib := distribute_one A
  right_distrib := distribute_two A
  natCast := number A
  natCast_zero := rfl
  natCast_succ := fun _ => (add_one A _).symm

scoped instance numStrict (A : World) : IsStrictOrderedRing A.N where
  __ := numCancel A
  zero_le_one := (pos_one A).le
  exists_pair_ne := ⟨_,_,(pos_one A).ne⟩
  mul_lt_mul_of_pos_left := fun _ => mult_lt A _
  mul_lt_mul_of_pos_right := by
    intro a t b c e
    rw [mul_comm b,mul_comm c];exact mult_lt A _ t _ _ e

scoped instance numCharZero (A : World) : CharZero A.N :=
  ⟨number_inj A⟩

theorem of_nat (A : World) (i : ℕ) : (i:A.N)=number A i := rfl

#print axioms numSemiring
#print axioms numStrict
#print axioms numCharZero

end
end GapStudy.ThreeSort.Local.Arith.Moves
