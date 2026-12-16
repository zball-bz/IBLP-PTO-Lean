import Carry.LocalFree
import Carry.Fork
import Carry.Digits
import OneYTruth.BareGap

/-! The unrestricted and guarded integer tables have the same limit
at every band count. The lower bound for free table codes uses the
new numerical board. The upper bound for bare cuts is Phyrion1343's
integer_points theorem, applied to each fixed band count. -/
namespace OneY.PairPTO.Window.Relax
open Ordinal
open OmegaY.PTO.Gap.Thin

theorem strict_free (r m : ℕ) : cost r m < seedRank (r+2) :=
  (Bare.Free.width_bound r m).trans_eq (Bare.integer_points (Nat.succ_pos r)).1

theorem complete (r : ℕ) : ceiling r = seedRank (r+2) := by
  refine le_antisymm ?_ (Stamp.lower r)
  rw [←exact_sup]
  exact ciSup_le fun m => (strict_free r m).le

theorem free_exact (r : ℕ) : (⨆ m : ℕ, cost r m)=seedRank (r+2) :=
  (exact_sup r).trans (complete r)

theorem each (r H : ℕ) : orderType r H < seedRank (r+2) := by
  by_cases e : 0<r
  · exact (Narrow.sharp r H e).trans (strict_free ..)
  have : r=0 := by omega
  subst r
  exact (Narrow.single H).trans (strict_free ..)

theorem joint (r : ℕ) :
    (seedWord (r+2)).val.values=[1,r+3] ∧
    Bare.pto (Bare.minus (r+1)) = ceiling r ∧
    Bare.pto (Bare.plus (r+1)) = ceiling r ∧
    (⨆ m, cost r m)=(⨆ m, fixed r m) ∧
    ceiling r = rho (seedWord (r+2)) := by
  obtain ⟨a,b⟩ := Bare.integer_points (Nat.succ_pos r)
  exact ⟨rfl,a.trans (complete r).symm,b.trans (complete r).symm,
    (free_exact r).trans (guarded r).symm,complete r⟩

theorem stabilizes (r n : ℕ) : Meter.Stable r n :=
  (Meter.criterion r).mp (complete r) n

theorem crosses (r n : ℕ) : ∃ H,
    Meter.entry (r+1) n (H+2)<fixed (r+1) (H+2) :=
  (Meter.target r).mp (complete (r+1)) n

theorem eventually_below (r n : ℕ) : ∃ a, ∀ H, a≤H →
    cost (r+1) n < rho (powerWord (r+2) (H+1)) ∧
    Meter.entry (r+1) n (H+2)=cost (r+1) n ∧
    (powerWord (r+2) (H+1)).val.values =
      (List.range (H+2)).map (fun x => (r+3)^x) := by
  obtain ⟨a,c⟩ := crosses r n
  refine ⟨a,fun H l => ⟨?_,Meter.finish c _ (by omega),Native.Mixed.values ..⟩⟩
  rw [←Cap.fixed_power (Nat.succ_pos r) H]
  refine ((Meter.cross r n a).mp c).trans_le ?_
  rw [finite,finite]
  exact (roundRank_strict _).monotone (by omega)

theorem two_blocks : ceiling 1 = rho (seedWord 3) ∧ (seedWord 3).val.values=[1,4] :=
  ⟨complete 1,rfl⟩

#print axioms strict_free
#print axioms complete
#print axioms joint
#print axioms each
#print axioms eventually_below
#print axioms two_blocks
end OneY.PairPTO.Window.Relax
