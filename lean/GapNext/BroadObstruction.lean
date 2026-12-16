import GapNext.BroadResult

/-! A generated counterexample to carrying one constant price for all children with any exception. The child really pays the first low row while an earlier exception in its own interval survives intact. -/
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

namespace Broad
open Latch

namespace Obstruction
open OneY OneY.Numeric YCertificate Native
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def R : ZeroY.Expr := ⟨[1,3,4,2,5,8,10,4,9,14,16,15],by simp [ZeroY.Legal]⟩
def Q : ZeroY.Expr := ⟨[1,3,4,2,5,8,10,4,9,14,16,21,26],by simp [ZeroY.Legal]⟩

theorem first_step : expand (headAt 11).val 1=Q := by
  let b : BadAt (base (headAt 11).val) 0 1 10 7 := ⟨rfl,rfl⟩
  apply ZeroY.Expr.ext
  erw [computed (x:=10) _ _ rfl b,active]
  decide +kernel

theorem generated : ExpansionPath (.seed 3) R := by
  have s : ExpansionPath (.seed 3) (headAt 11).val :=
    OneY.Star.A_path.trans (path_take OneY.Star.A 11)
  have p := s.tail 1
  rw [first_step] at p
  exact (p.trans (path_take Q 12)).trans (YCertificate.lower _ _ rfl rfl (by decide) (by decide))

def witness : GeneratedExpr := ⟨R,3,generated⟩
abbrev data := scores (word R)

theorem located : rho Sixteen.point < rho witness ∧ rho witness < rho (headAt 11) := by
  refine ⟨(typein_lt_typein GeneratedLt).mpr
    (ZeroY.SeqLt.take_lt (s:=R.values) (n:=11) (by decide)),(typein_lt_typein GeneratedLt).mpr ?_⟩
  apply ZeroY.SeqLt.of_first_difference (s:=R.values) (t:=(headAt 11).val.values)
    (c:=10) (by decide) (by decide) _ (by decide)
  intro i hi
  rw [←List.getElem?_take_of_lt hi,←List.getElem?_take_of_lt (l:=(headAt 11).val.values) hi]
  rfl

theorem bad : findBadRoot R.values R.legal 11=some ⟨0,0,9⟩ := by rfl
theorem prior : Hazard 11 data 9 10 3 := by
  exact ⟨⟨7,8,⟨by decide,by decide,show 0<1 by decide⟩,⟨by decide,by decide,show 0<1 by decide⟩,
    by decide,show 0<1 by decide⟩,by decide,by decide,show 0<1 by decide,by decide,show 1<2 by decide⟩

theorem danger : Hazard 12 data 9 10 3 := prior.trim (by decide)
theorem preserved : Hazard 13 (data.copy 9 11 0 0) 9 10 3 := by
  have e : Agree 11 data (data.copy 9 11 0 0) := by
    intro i x y _ _ v
    rw [Scores.copy,Score.copy_internal v]
  exact (prior.read e).trim (by decide)

theorem strict_cost (G : Book) (f : G.fits 12 data) (r : G.permit data 11 9 0 0) :
    G.token 14 (data.copy 9 11 0 0) 9 < G.token 12 data 9 := by
  let m : Move data 11 9 0 0 := ⟨⟨by decide,by decide,show 1≤1 by decide⟩,G.core f⟩
  exact (G.pay f m r).2.payer danger.second

theorem no_flat (G : Book) (f : G.fits 12 data) (r : G.permit data 11 9 0 0) (α : O)
    (flat : ∀ {n D z x p}, G.fits n D → Hazard n D z x p → G.token n D z=α) : False := by
  let m : Move data 11 9 0 0 := ⟨⟨by decide,by decide,show 1≤1 by decide⟩,G.core f⟩
  have h := strict_cost G f r
  rw [flat f danger,flat (G.pay f m r).1 (preserved.trim (by decide))] at h
  exact lt_irrefl _ h

#print axioms no_flat
#print axioms located
#print axioms bad
#print axioms strict_cost
end Obstruction
end Broad
end Twin
end GapStudy.GapNext.Leaf
