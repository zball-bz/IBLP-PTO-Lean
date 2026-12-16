import GapNext.LeafColor

/-! A gap of order type ω^k between the last two low prices suffices for
k remaining high children. Repeated insertions strictly below its end do not exhaust the old gap. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


abbrev O := Ordinal.{0}
noncomputable def block (k : ℕ) : O := ω ^ (k:O)

theorem block_pos (k : ℕ) : 0 < block k := opow_pos _ omega0_pos
theorem block_mono : StrictMono block :=
  fun _ _ l => (isNormal_opow one_lt_omega0).strictMono (Nat.cast_lt.mpr l)
theorem absorb (l : i < j) : block i+block j=block j :=
  add_of_omega0_opow_le (block_mono l) le_rfl

theorem push_left {a b : O} (h : a + block i ≤ b) : a < b :=
  (lt_add_of_pos_right a (block_pos _)).trans_le h

structure Bank (n : ℕ) (D : Scores) (θ : O) extends Colors n D where
  tag : ℕ → ℕ → O
  up : ∀ {x i j}, x < n → i < j → j ≤ D 0 x x → tag x i < tag x j
  cap : ∀ {x}, x < n → tag x (D 0 x x) < θ
  room : ∀ {x}, x < n → tag x (D 0 x x-1) + block (count x) ≤ tag x (D 0 x x)
  share : ∀ {x y i}, x ≤ y → y < n → i ≤ D 0 x y → tag x i = tag y i

namespace Bank
variable {θ : O} (B : Bank n D θ)

def trim (h : m ≤ n) : Bank m D θ where
  toColors := B.toColors.trim m h
  tag := B.tag
  up l := B.up (l.trans_le h)
  cap l := B.cap (l.trans_le h)
  room l := B.room (l.trans_le h)
  share e k := B.share e (k.trans_le h)

theorem le (l : x < n) (a : i ≤ j) (t : j ≤ D 0 x x) : B.tag x i ≤ B.tag x j :=
  a.lt_or_eq.elim (fun s => (B.up l s t).le) (fun e => e ▸ le_rfl)

noncomputable def splitAt (c u : ℕ) := B.tag c (D 0 c c-1) + block (B.value c u)

theorem split_lo (c u : ℕ) : B.tag c (D 0 c c-1) < B.splitAt c u := push_left le_rfl

theorem split_hi (e : Star D n c u) : B.splitAt c u < B.tag c (D 0 c c) :=
  (add_lt_add_right (block_mono (B.limit e)) _).trans_le (B.room (e.lt.trans e.last))

theorem split_stays (e : Star D n c u) :
    B.splitAt c u + block (B.count c) ≤ B.tag c (D 0 c c) := by
  rw [splitAt,add_assoc,absorb (B.limit e)]
  exact B.room (e.lt.trans e.last)

theorem slot_lo (h : Pay D n c u k j) (r : Score.branch (D 0) c k 0 x) (xn : x < n)
    (t : i < D 0 c c) : B.tag x i < B.splitAt c u := by
  rw [← B.share r.2.1 xn (t.le.trans r.2.2)]
  exact (B.le (h.cu.trans h.un) (by omega) (Nat.sub_le _ _)).trans_lt (B.split_lo _ _)

theorem slot_hi (h : Pay D n c u k j) (r : Score.branch (D 0) c k 0 x) (xn : x < n) :
    B.splitAt c u < B.tag x (D 0 c c) := by
  rw [← B.share r.2.1 xn r.2.2]
  exact B.split_hi (h.higher r.1)

#print axioms split_stays
end Bank
end GapStudy.GapNext.Leaf

