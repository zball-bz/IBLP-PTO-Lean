/-
Proofs adapted from ACA/GuardRank in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
The empty chain itself contributes a further point above all ranks in the simulated order.
-/
import OneYTruth.ACA.GuardRank

namespace OneY.PairPTO.ACA.Geo.GuardKB
open Calibration Ordinal
variable (A : Presentation) (valid : Nat → Prop) (len : Nat → Nat)
  (digit : Nat → Nat → Nat)

theorem strict_type [IsWellOrder Nat (Lt valid len digit)] (chains : Contains A valid len digit) :
    A.otp < type (Lt valid len digit) := by
  letI := A.wo
  let R := Lt valid len digit
  obtain ⟨f,all⟩ := chains
  have rank (a : Nat) : ∀ (k : Nat) (t : Nat → Nat) (x : Nat), t k = a →
      (∀ i, i+1 < k+1 → A.lt (t (i+1)) (t i)) →
      valid x → len x = k+1 → (∀ i, i < k+1 → digit x i = f i (t i)) →
      typein A.lt a ≤ typein R x := by
    induction a using A.wo.wf.induction with
    | h a ih =>
      intro k t x e dec vx lx dx
      apply le_of_forall_lt
      intro o ho
      obtain ⟨b,rfl⟩ := typein_surj A.lt (ho.trans (typein_lt_type _ _))
      have ba := (typein_lt_typein A.lt).mp ho
      let s := fun i => if i < k+1 then t i else b
      have d : ∀ i, i+1 < k+2 → A.lt (s (i+1)) (s i) := by
        intro i hi
        by_cases h : i < k
        · simpa [s,h,show i < k+1 by omega] using dec i (by omega)
        · obtain rfl : i = k := by omega
          simpa [s,e] using ba
      obtain ⟨y,vy,ly,dy⟩ := all (k+2) s d
      have desc : R y x := by
        refine .inr ⟨vy,vx,.inr ⟨?_,.inl (by omega)⟩⟩
        intro i hi
        rw [dy i (by omega),dx i (by omega)]
        simp [s,show i < k+1 by omega]
      exact lt_of_le_of_lt (ih b ba (k+1) s y (by simp [s]) d vy ly dy)
        ((typein_lt_typein R).mpr desc)
  obtain ⟨root,vr,lr,_⟩ := all 0 (fun _ => 0) (by intro i hi; omega)
  apply lt_of_le_of_lt _ (typein_lt_type R root)
  apply le_of_forall_lt
  intro o ho
  obtain ⟨a,rfl⟩ := typein_surj A.lt ho
  obtain ⟨x,vx,lx,dx⟩ := all 1 (fun _ => a) (by intro i hi; omega)
  exact lt_of_le_of_lt (rank a 0 (fun _ => a) x rfl (by intro i hi; omega) vx lx dx)
    ((typein_lt_typein R).mpr (.inr ⟨vx,vr,.inr ⟨fun i h => by omega,.inl (by omega)⟩⟩))


#print axioms strict_type
end OneY.PairPTO.ACA.Geo.GuardKB
