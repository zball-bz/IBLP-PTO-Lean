import ZThree.Steps
import JointNext.First

/-! The exceptional level zero, the two intermediate terms, and
the positive fragments in a single iBLP notation. -/
namespace GapStudy.Joint
open ThreeSort ThreeSort.Arithmetic Fragments
open IBLP IBLP.Shift IBLP.WF030

def caPoint : ℕ → Diagram
  | 0 => fromLimit 0 [1]
  | j+1 => point j

theorem caPath (j : ℕ) : Path D (caPoint j) := by
  cases j with
  | zero => rw [caPoint,from01];exact YNext.Stair.four_path
  | succ j => exact IBLP.Shift.TR.seed_path j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem early_steps : R (caPoint 0) < R IBLP.B ∧
    R IBLP.B < R (op D 1) ∧ R (op D 1)<R (caPoint 1) := by
  rw [caPoint,from01,caPoint]
  refine ⟨proper_lt (sound030.ofPath Path.belowB) ?_ ?_,
    proper_lt (sound030.next 1) ?_ ?_,
    proper_lt (sound030.next 2) (sound030.nested (by decide : 1≤2)) ?_⟩
  · exact ⟨IBLP.B.drop 4,rfl⟩
  · decide +kernel
  · change op D 0 <+: op D 1
    exact sound030.nested (by decide)
  · decide +kernel
  intro eq
  have y := IBLP.Shift.TR.seed_len 0
  change (point 0).length+1=8 at y
  rw [←eq] at y
  have z : (op D 1).length=6 := by cbv
  omega

theorem caPoint_strict : StrictMono (fun j => R (caPoint j)) := by
  apply strictMono_nat_of_lt_succ
  intro j
  cases j with
  | zero => exact early_steps.1.trans (early_steps.2.1.trans early_steps.2.2)
  | succ j => exact ordered_points (Nat.lt_succ_self j)

theorem rowFamily.every_level (f : rowFamily) (j : ℕ) :
    size Primitive.reading (Tagged.T j) = R (caPoint j) ∧
    size convention (Tagged.T j) = R (caPoint j) := by
  cases j with
  | zero => exact ⟨(Recode.level _).trans one_zero.symm,one_zero.symm⟩
  | succ j => exact f.level j

theorem rowFamily.all_cuts (f : rowFamily) (j : ℕ) :
    RealizedAt (Tagged.T j) (caPoint j) :=
  exact_spectrum (Tagged.mono (Nat.zero_le _)) (caPath j) (f.every_level j).2

theorem rowFamily.rec_strict (f : rowFamily) :
    StrictMono (fun j => size convention (Tagged.T j)) := by
  intro j k l
  dsimp only
  rw [(f.every_level j).2,(f.every_level k).2]
  exact caPoint_strict l

theorem rowFamily.absolute_price (f : rowFamily) (j : ℕ) :
    ∃ q : Primitive.Presented, q.otp=R (caPoint j) ∧
      ∀ k, proven Primitive.reading (Tagged.T k) q ↔ j<k := by
  obtain ⟨p,h,e⟩ := (Primitive.full_spectrum (Tagged.mono (Nat.zero_le (j+1)))).mpr
    ((caPoint_strict (Nat.lt_succ_self _)).trans_eq (f.every_level (j+1)).1.symm)
  refine ⟨p,e,fun k => ⟨fun m => ?_,fun m => h.mono (Tagged.mono m)⟩⟩
  apply caPoint_strict.lt_iff_lt.mp
  have t := (Primitive.full_spectrum (Tagged.mono (Nat.zero_le k))).mp ⟨p,m,e⟩
  exact t.trans_eq (f.every_level k).1

#print axioms early_steps
#print axioms caPoint_strict
#print axioms rowFamily.every_level
#print axioms rowFamily.all_cuts
#print axioms rowFamily.absolute_price
end GapStudy.Joint
