import GapNext.LeafReserve

/-! Inserting one price below the old final row. The input copy uses the
new price. The relocated old branch retains the old final price one row higher. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Bank
variable {θ : O} (B : Bank n D θ)
noncomputable section

def cutTag (c u k x i : ℕ) :=
  if Score.branch (D 0) c k 0 x ∧ i=D 0 c c then B.splitAt c u else B.tag x i

def oldTag (c u k x i : ℕ) :=
  if Score.branch (D 0) c k 0 x ∧ D 0 c c < i then B.tag x (i-1) else B.cutTag c u k x i

def nextTag (c u k x i : ℕ) :=
  if x<u then B.cutTag c u k x i else B.oldTag c u k (orig c u x) i

theorem tag_old (h : Pay D n c u k j) (x i : ℕ) :
    B.nextTag c u k (old c u x) i=B.oldTag c u k x i := by
  rw [nextTag,orig_old h.cu]
  rcases lt_or_ge x c with t|t
  · rw [old_of_lt t,if_pos (t.trans h.cu),oldTag,
      if_neg (fun p => t.not_ge p.1.2.1)]
  rw [old_of_ge t,if_neg (by have := h.cu;omega)]

theorem cut_le (h : Pay D n c u k j) (v : x < n) (i : ℕ) :
    B.cutTag c u k x i ≤ B.tag x i := by
  unfold cutTag
  split
  · next z =>
    obtain ⟨r,rfl⟩ := z
    exact (B.slot_hi h r v).le
  exact le_rfl

theorem low_fixed (e : k=0) (x i : ℕ) : B.cutTag c u k x i = B.tag x i := by
  simp [cutTag,Score.branch,e]

theorem old_fixed (e : k=0) (x i : ℕ) : B.oldTag c u k x i = B.tag x i := by
  simp [oldTag,cutTag,Score.branch,e]

theorem cut_up (h : Pay D n c u k j) (l : x < n) (a : i < t) (r : t ≤ D 0 x x) :
    B.cutTag c u k x i < B.cutTag c u k x t := by
  unfold cutTag
  split_ifs
  · omega
  · exact (B.slot_hi h ‹_ ∧ _›.1 l).trans (by
      rw [←show i=D 0 c c from ‹_ ∧ _›.2]
      exact B.up l a r)
  · exact B.slot_lo h ‹_ ∧ _›.1 l (by omega)
  exact B.up l a r

theorem cut_room (h : Pay D n c u k j) (v : x < n) :
    B.cutTag c u k x (D 0 x x-1) + block (B.toColors.left c u k x) ≤
      B.cutTag c u k x (D 0 x x) := by
  conv_rhs => rw [cutTag]
  split
  · next l =>
    rcases l.1.2.1.lt_or_eq with q|rfl
    · have := h.d.low.strict q v
      have := l.1.2.2
      have := l.2
      omega
    have p : k=1 := by have := l.1.1;have := h.band;omega
    rw [Colors.left,if_pos ⟨p,rfl⟩,splitAt]
    exact add_le_add (B.cut_le h v _) le_rfl
  exact (add_le_add (B.cut_le h v _)
    (block_mono.monotone (B.toColors.left_le h _))).trans (B.room v)

#print axioms tag_old
end
end Bank
end GapStudy.GapNext.Leaf

