import GapNext.TwinAccount

/-! Charges on every relocated original pair remain coherent with the inserted ordinal interval. -/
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

variable {G : Book}
namespace Account
variable {θ : O} (B : Account G (u+1) D θ) (H : Billing G D u c k j)
noncomputable section
include H

abbrev endRow (D : Scores) (c u k x : ℕ) := Score.updated (D 0) c u k 0 x x

theorem new_height (l : x<u+1) :
    endRow D c u k x=if Score.branch (D 0) c k 0 x then D 0 x x+1 else D 0 x x := by
  rw [←H.height_shift l,Scores.copy,Score.copy_old H.lt le_rfl]

theorem level (l : x<u+1) (r : Score.branch (D 0) c k 0 x) :
    D 0 c c≤D 0 x x := by
  rcases r.2.1.lt_or_eq with t|rfl
  · exact r.2.2.trans (H.d.low.strict t l).le
  exact le_rfl

theorem old_up (l : x<u+1) (m : i<t) (v : t ≤ endRow D c u k x) :
    B.oldTag c k x i<B.oldTag c k x t := by
  rw [new_height H l] at v
  by_cases f : Score.branch (D 0) c k 0 x
  · rw [if_pos f] at v
    rw [oldTag,oldTag,if_pos f,if_pos f]
    have a := level H l f
    rcases lt_trichotomy t (D 0 c c) with h|h|h
    · rw [if_pos h,if_pos (m.trans h)]
      exact B.up l m (h.le.trans a)
    · subst t
      rw [if_pos m,if_neg (lt_irrefl _),if_pos rfl]
      exact (B.le l (show i≤D 0 c c-1 by omega) (by omega)).trans_lt
        (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
    rw [if_neg h.not_gt,if_neg h.ne']
    rcases lt_trichotomy i (D 0 c c) with w|w|w
    · rw [if_pos w]
      exact B.up l (by omega) (by omega)
    · subst i
      rw [if_neg (lt_irrefl _),if_pos rfl]
      exact (B.earlier_lt H f l).trans_le (B.le l (by omega) (by omega))
    rw [if_neg w.not_gt,if_neg w.ne']
    exact B.up l (by have := H.d.low.diag (H.lt.trans H.un);omega) (by omega)
  rw [if_neg f] at v
  rw [oldTag,oldTag,if_neg f,if_neg f]
  exact B.up l m v

theorem old_top (l : x<u+1) : B.oldTag c k x (endRow D c u k x) = B.tag x (D 0 x x) := by
  rw [new_height H l]
  by_cases f : Score.branch (D 0) c k 0 x
  · have v := level H l f
    rw [if_pos f,oldTag,if_pos f,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]
  rw [if_neg f,oldTag,if_neg f]

theorem old_le (l : x≤y) (v : y<u+1) (r : i ≤ Score.updated (D 0) c u k 0 x y) :
    B.oldTag c k x i ≤ B.tag x (D 0 x y) := by
  have f := H.d.low.bound_le l v
  have q := l.trans_lt v
  unfold Score.updated at r
  rw [oldTag]
  split
  · next p =>
    rw [H.d.rise (H.higher p.1)] at r
    split
    · exact B.le q (by split at r <;> omega) f
    split
    · exact (B.earlier_lt H p q).le.trans (B.le q (by split at r <;> omega) f)
    exact B.le q (by split at r <;> omega) f
  next z =>
  rw [if_neg (fun p => z p.1)] at r
  exact B.le q r f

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
  have h := H.d.low.diag (H.lt.trans H.un)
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
  · have g := (H.d.low.branch_iff l v d).mp f
    rw [if_pos ⟨f,d⟩,H.d.rise (H.higher f.1)] at r
    rw [oldTag,oldTag,if_pos f,if_pos g,if_pos f,if_neg a,if_neg a]
    by_cases e : i=D 0 c c
    · rw [if_pos e,if_pos e,earlier,earlier,
        B.same l v (show D 0 c c-1 ≤ D 0 x y by omega)
          (by have := level H (l.trans_lt v) f;omega)]
      exact ⟨le_rfl,fun _ => rfl⟩
    rw [if_neg e,if_neg e]
    have b := B.basic l v (show i-1 ≤ D 0 x y by omega)
    exact ⟨b.1,fun q => b.2 (by omega)⟩
  have g := mt (H.d.low.branch_iff l v d).mpr f
  rw [if_neg (fun p => f p.1)] at r
  rw [oldTag,oldTag,if_neg f,if_neg g,if_neg f]
  exact B.basic l v r

#print axioms old_coherent
end
end Account

end Twin
end GapStudy.GapNext.Leaf
