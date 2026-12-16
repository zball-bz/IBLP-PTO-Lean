import GapNext.ShutterWake

/-! One descendant of the first fundamental term already supplies an arbitrary finite staircase of distinct hazard roots, all at their exact low heights. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Twin
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

namespace Shutter
open Latch
namespace Twelve
open OneY OneY.Numeric Native Blocks
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem life (n : ℕ) : ExpansionPath (.seed 3) (wake n) :=
  ((path.tail n).trans (path_take _ _)).tail 1

def site (n : ℕ) : GeneratedExpr := ⟨_,3,life n⟩
def cap : GeneratedExpr := ⟨_,3,path⟩

theorem block (l : m<n) :
    Hazard (roof n) (board n) (last n) (endAt n) (hub m) ∧
    board n 0 (hub m) (endAt n)=3+m ∧ board n 0 (hub m) (hub m)=3+m := by
  have t : last n<endAt n := by unfold last endAt;omega
  have r : hub m<last n := by unfold hub last off offset;omega
  have g : Agree (endAt n) (board n) (chart n) := fun _ a v => keep a v _
  have z : Second (roof n) (board n) (last n) := by
    have h : Second (endAt n) (board n) (last n) := Agree.second g.symm ⟨_,_,pair le_rfl t⟩
    exact second_mono h (end_lt n).le
  exact ⟨⟨z,t,end_lt n,(seam n).symm ▸ (show 0<1 by decide),r.le,
    (by rw [older l];omega)⟩,older l,(keep le_rfl (r.trans t) _).trans (level l.le)⟩

theorem found (n : ℕ) : Tall (site (n+1)) := by
  have f := block (Nat.lt_succ_self n)
  exact ⟨_,_,_,f.1,by change 2<board _ 0 _ _;rw [f.2.2];omega⟩

theorem limit : rho cap<rho OneY.Star.a := by
  apply (typein_lt_typein GeneratedLt).mpr
  apply ZeroY.SeqLt.of_first_difference (s:=U.values) (t:=OneY.Star.A.values)
    (c:=11) (by decide) (by decide) _ (by decide)
  intro i h
  rw [←List.getElem?_take_of_lt h,←List.getElem?_take_of_lt (l:=OneY.Star.A.values) h]
  rfl

theorem below (n : ℕ) : rho (site (n+1))<rho cap := by
  have f : ExpansionPath U (wake (n+1)) :=
    ((ExpansionPath.single U _).trans (path_take _ _)).tail 1
  rcases f.eq_or_strictDescent with h|h
  · have g : roof (n+1)=13 := congrArg (fun t => t.values.length) h
    rw [extent] at g
    unfold endAt off offset at g
    omega
  exact (typein_lt_typein GeneratedLt).mpr
    ((generated_exprLt_iff OneYTruth.WellOrdering.expansion_wellFounded _ _).mpr h)

theorem result (n : ℕ) :
    rho (headAt 11)<rho (site (n+1)) ∧ rho (site (n+1))<rho cap ∧
      Alert (site (n+1)) (3+n) := by
  have l : rho (headAt 11) ≤ rho (site (n+1)) := first.2 ⟨_,found n,rfl⟩
  have f := block (Nat.lt_succ_self n)
  refine ⟨l.lt_of_ne ?_,below n,_,_,_,f.1,f.2.1.ge,f.2.2.ge⟩
  intro e
  have eq := (typein_injective GeneratedLt) e
  have h : 11=roof (n+1) := congrArg (fun t => t.val.values.length) eq
  rw [extent] at h
  unfold endAt off offset at h
  omega

#print axioms result
#print axioms block
end Twelve
end Shutter
end Twin
end GapStudy.GapNext.Leaf
