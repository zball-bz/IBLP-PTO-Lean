import GapNext.ShutterProjection

/-! The eleven-letter expression itself is the least native position with a hazard paid by a hub higher than two. -/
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

abbrev raw (t : GeneratedExpr) := scores (word t.val)
def Alert (t : GeneratedExpr) (h : ℕ) : Prop :=
  ∃ z x p, Hazard t.val.values.length (raw t) z x p ∧ h≤raw t 0 p x ∧ h≤raw t 0 p p

theorem stop : Hazard 11 (raw (headAt 11)) 9 10 7 := by
  exact ⟨⟨7,8,⟨by decide,by decide,show 0<1 by decide⟩,⟨by decide,by decide,show 0<1 by decide⟩,
    by decide,show 0<1 by decide⟩,by decide,by decide,show 0<1 by decide,by decide,show 1<2 by decide⟩

def Tall (t : GeneratedExpr) := ∃ z x p, Hazard t.val.values.length (raw t) z x p ∧
  2<raw t 0 p p

theorem first : IsLeast {α | ∃ t : GeneratedExpr, Tall t ∧ α=rho t} (rho (headAt 11)) := by
  refine ⟨⟨headAt 11,⟨9,10,7,stop,show 2<3 by decide⟩,rfl⟩,?_⟩
  rintro _ ⟨t,⟨z,x,p,d,l⟩,rfl⟩
  exact le_of_not_gt fun h => l.ne ((before h).dry d).1.symm

def U : ZeroY.Expr := ⟨[1,3,4,2,5,8,10,4,9,14,17,9,14],by simp [ZeroY.Legal]⟩
def V : ZeroY.Expr := ⟨[1,3,4,2,5,8,10,4,9,14,17,9,14,17],by simp [ZeroY.Legal]⟩

open YCertificate in
theorem step : expand OneY.Star.A 1=V := by
  let b : BadAt (base OneY.Star.A) 0 0 11 8 := ⟨rfl,rfl⟩
  apply ZeroY.Expr.ext
  erw [computed (x:=11) _ _ rfl b,active]
  decide +kernel

theorem chain : ExpansionPath OneY.Star.A U := by
  have v := ExpansionPath.single OneY.Star.A 1
  rw [step] at v
  exact v.trans (path_take V 13)

theorem path : ExpansionPath (.seed 3) U := OneY.Star.A_path.trans chain
theorem bad : BadAt (word U) 1 0 12 7 := ⟨rfl,rfl⟩
theorem root : findBadRoot U.values U.legal 12 = some ⟨1,0,7⟩ := by rfl

abbrev chart (n : ℕ) := scores (word (expand U n))
abbrev cols (n : ℕ) := (expand U n).values.length
abbrev M (i : ℕ) := expandedMountain (word U) bad i
abbrev off (n : ℕ) := offset 7 12 n

theorem read (v : y<cols n) (i x : ℕ) : chart n i x y = score (M i) x y :=
  paid_score (t:=U) rfl bad root n v

theorem length (n : ℕ) : cols n = 12+off n := by
  change (expandValues U.values U.legal n).length = _
  rw [expandValues_of_badRoot _ _ _ root,reconstructedValues_length]
  rfl

#print axioms first
end Twelve
end Shutter
end Twin
end GapStudy.GapNext.Leaf
