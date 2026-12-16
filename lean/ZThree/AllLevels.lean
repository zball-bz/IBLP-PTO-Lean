import ZThree.Equality
import ZThree.Ladder

/-! All finite levels including the conservative zero-level
extension of second-order arithmetic. In the separating result the
program is fixed before quantifying over the proving fragment. -/
namespace GapStudy.Joint
open ThreeSort ThreeSort.Arithmetic Fragments
open IBLP IBLP.Shift IBLP.WF030

theorem ca_all (r : ℕ) :
    size Primitive.reading (Tagged.T r) = R (caPoint r) ∧
    size convention (Tagged.T r) = R (caPoint r) := all_rows.every_level r

theorem ca_spectrum (r : ℕ) : RealizedAt (Tagged.T r) (caPoint r) := all_rows.all_cuts r

theorem ca_strict : StrictMono (fun r => size convention (Tagged.T r)) :=
  all_rows.rec_strict

theorem ca_below_z3 (r : ℕ) : size convention (Tagged.T r)<size convention Tagged.Z := by
  have h : size convention (Tagged.T (r+1)) < size convention Tagged.Z := by
    rw [(pi2_ca r).2,z3.2]
    exact root_step r
  exact (ca_strict (Nat.lt_succ_self r)).trans h

theorem ca_threshold (r : ℕ) :
    ∃ p : Primitive.Presented, p.otp=R (caPoint r) ∧
      (∀ k, proven Primitive.reading (Tagged.T k) p ↔ r<k) ∧
      proven Primitive.reading Tagged.Z p := by
  obtain ⟨p,e,h⟩ := all_rows.absolute_price r
  exact ⟨p,e,h,((h (r+1)).mpr (Nat.lt_succ_self _)).mono (Tagged.included _)⟩

theorem between_zero_and_one :
    size convention (Tagged.T 0)<R (fromLimit 0 [2]) ∧
    R (fromLimit 0 [2])<R (op D 1) ∧
    R (op D 1)<size convention (Tagged.T 1) := by
  rw [(ca_all 0).2,(ca_all 1).2,from02]
  exact early_steps

#print axioms ca_all
#print axioms ca_spectrum
#print axioms ca_strict
#print axioms ca_below_z3
#print axioms ca_threshold
#print axioms between_zero_and_one
end GapStudy.Joint
