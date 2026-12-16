import GapNext.FanOld

/-! On a relocated pair all charges up to the effective row remain coherent, including the strict lower-row equality. -/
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

namespace Account
variable {θ : O} (B : Account (u+1) D θ) (H : Charge D u c k j)
noncomputable section
include H

omit H in
theorem basic (l : x≤y) (v : y<u+1) (r : i ≤ D 0 x y) :
    B.tag y i ≤ B.tag x i ∧ (i<D 0 x x → B.tag y i=B.tag x i) :=
  ⟨B.carry l v r,B.same l v r⟩

omit H in
theorem fixed (z : i<D 0 c c) (x : ℕ) :
    B.oldTag c k x i=B.tag x i := by simp [oldTag,z]

theorem old_coherent (l : x≤y) (v : y<u+1) (r : i ≤ Score.updated (D 0) c u k 0 x y) :
    B.oldTag c k y i ≤ B.oldTag c k x i ∧
    (i<endRow D c u k x → B.oldTag c k y i=B.oldTag c k x i) := by
  have h := H.sep.low.diag (H.lt.trans H.un)
  unfold Score.updated at r
  rw [new_height H (l.trans_lt v)]
  by_cases a : i < D 0 c c
  · rw [B.fixed a,B.fixed a]
    have w := B.basic l v (show i≤D 0 x y by split at r <;> omega)
    refine ⟨w.1,fun s => w.2 ?_⟩
    split at s
    · next f => exact a.trans_le (level H (l.trans_lt v) f)
    exact s
  have d : D 0 c c ≤ D 0 x y := by split at r <;> omega
  by_cases f : Score.branch (D 0) c k 0 x
  · have g := (H.sep.low.branch_iff l v d).mp f
    rw [if_pos ⟨f,d⟩,H.sep.rise (H.higher f.1)] at r
    rw [oldTag,oldTag,if_pos f,if_pos g,if_pos f,if_neg a,if_neg a]
    by_cases e : i=D 0 c c
    · rw [if_pos e,if_pos e,earlier,earlier,
        B.same l v (show D 0 c c-1 ≤ D 0 x y by omega)
          (by have := level H (l.trans_lt v) f;omega)]
      exact ⟨le_rfl,fun _ => rfl⟩
    rw [if_neg e,if_neg e]
    have b := B.basic l v (show i-1 ≤ D 0 x y by omega)
    exact ⟨b.1,fun q => b.2 (by omega)⟩
  have g := mt (H.sep.low.branch_iff l v d).mpr f
  rw [if_neg (fun p => f p.1)] at r
  rw [oldTag,oldTag,if_neg f,if_neg g,if_neg f]
  exact B.basic l v r

#print axioms old_coherent
end
end Account
end Fan
end GapStudy.GapNext.Leaf

