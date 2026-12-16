import GapNext.FanEntries

/-! A strict bound at the six-letter prefix. No assumption about the value of the seven- or twelve-letter extension enters the proof. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Fan
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

namespace Six
open OneY OneY.Numeric Native Blocks
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

theorem adjacent (s : Star (chart n) (cols n) x y) : y=x+1 := by
  rcases high s with ⟨rfl,rfl⟩|⟨w,rfl,rfl⟩ <;> omega

theorem separated (n : ℕ) : Separated (cols n) (chart n) := by
  refine ⟨scores_valid _ _ _,?_,?_,?_,?_,?_,?_⟩
  · intro x y e
    rcases high e with ⟨rfl,rfl⟩|⟨w,rfl,rfl⟩
    · rw [read e.last,Blocks.first bad _ (by decide) (by decide)]
      rfl
    rw [read e.last,within bad 1 w le_rfl (by decide) (by decide),raised_above _ le_rfl]
    rfl
  · intro x y e
    rcases high e with ⟨rfl,rfl⟩|⟨w,rfl,rfl⟩
    · rw [read e.last,read (e.lt.trans e.last),Blocks.first bad _ le_rfl (by decide),
        Blocks.first bad _ le_rfl (by decide)]
      rfl
    rw [high_left (e.lt.trans e.last),high_right e.last]
    omega
  · intro x y e a b g f _ _
    have := adjacent e
    omega
  · intro x y e b v r
    rcases high e with ⟨rfl,rfl⟩|⟨w,rfl,rfl⟩
    · exact (front_zero le_rfl (by decide) v r).1
    exact child v r
  · intro x y e _ a p q
    have := adjacent e
    exact (show a=y by omega).symm ▸ e
  intro x y e l b p q r
  rcases high e with ⟨rfl,rfl⟩|⟨w,rfl,rfl⟩
  · have h := (front_zero le_rfl (by decide) p q).2
    have g : b=2 := by
      by_contra z
      exact r.ne' (h (by omega))
    subst b
    exact ⟨rfl,fun a s => (front_zero (by decide) (by decide) a s).2 a⟩
  rw [high_left (e.lt.trans e.last)] at l
  omega

theorem branches (n : ℕ) : rho (OneY.Star.branch word6 n) ≤ depth bound :=
  rank_bound (t:=OneY.Star.branch word6 n) (D:=chart n)
    (shallow.expand n) (fun _ _ _ => rfl) (separated n)

theorem six_cap : rho word6 ≤ depth bound := by
  rw [←(OneY.Star.cofinal word6 (OneY.Star.grows word6 (k:=1) (j:=0) (y:=3) bad)).2]
  exact Ordinal.iSup_le_iff.mpr branches

theorem six_strict : rho Dormant.word5 < rho word6 ∧ rho word6 < SpineOrder.rank 7 :=
  ⟨(typein_lt_typein GeneratedLt).mpr
    (ZeroY.SeqLt.take_lt (s:=six.values) (n:=5) (by decide)),six_cap.trans_lt strict⟩

theorem weak : rho word6 < Fragments.size ThreeSort.Arithmetic.convention Weak.W :=
  six_strict.2.trans (Spines.strict 7)

open OmegaY.PTO.Gap
theorem bare : rho word6 < Thin.Bare.pto (Thin.Bare.Reglue.loose 0) :=
  weak.trans_eq Weak.exact_pto

#print axioms six_strict
#print axioms weak
#print axioms bare
end Six
end Fan
end GapStudy.GapNext.Leaf

