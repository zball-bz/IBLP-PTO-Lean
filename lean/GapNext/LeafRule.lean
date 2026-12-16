import GapNext.DynamicClosure

/-! Two-band geometry in which a high edge ends in a column isolated on its
right and from intervening sources on its left. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


structure Star (D : Scores) (n x y : ℕ) : Prop where
  lt : x < y
  last : y < n
  hit : 0 < D 1 x y

structure Diagram (n : ℕ) (D : Scores) : Prop where
  ok : D.Valid 2 n
  cap : ∀ {x y}, Star D n x y → D 1 x y = 1
  rise : ∀ {x y}, Star D n x y → D 0 y y = D 0 x x + 1
  leaf : ∀ {x y}, Star D n x y → ∀ {a b}, x < a → a ≤ y → y ≤ b → a < b → b < n →
    D 0 a b = 0

structure Pay (D : Scores) (n c u k j : ℕ) : Prop where
  d : Diagram n D
  cu : c < u
  un : u < n
  band : k < 2
  fee : j + 1 ≤ D k c u

abbrev fresh (n c u : ℕ) := n+(u-c)

theorem Diagram.low (h : Diagram n D) : Score.Valid (D 0) n := h.ok.layer (by decide)
theorem Diagram.full (h : Diagram n D) (s : Star D n x y) : D 0 x y = D 0 x x :=
  h.ok.lower (by decide) (by decide) s.lt s.last s.hit

theorem Diagram.trim (h : Diagram n D) (a : m ≤ n) : Diagram m D := by
  have lift {x y} (s : Star D m x y) : Star D n x y := ⟨s.lt,s.last.trans_le a,s.hit⟩
  refine ⟨⟨?_,fun _ b l m => h.ok.lower (by assumption) b l (m.trans_le a)⟩,
    fun s => h.cap (lift s),fun s => h.rise (lift s),
    fun {_ _} s {_ _} l k e f t => h.leaf (lift s) l k e f (t.trans_le a)⟩
  intro i l
  let w := h.ok.layer l
  exact ⟨fun p => w.diag (p.trans_le a),fun e p => w.bound e (p.trans_le a),
    fun e p => w.strict e (p.trans_le a),fun s t p => w.same s t (p.trans_le a)⟩

namespace Pay
variable (h : Pay D n c u k j)
include h
theorem live : D 0 c u > 0 := by
  have hk := h.band
  have f := h.fee
  rcases k with _|k
  · exact lt_of_lt_of_le (Nat.succ_pos _) f
  rw [h.d.ok.lower (show 0 < k+1 by omega) hk h.cu h.un (by omega)]
  exact h.d.low.diag (h.cu.trans h.un)

theorem higher (p : 0 < k) : Star D n c u := by
  have l : k=1 := by have := h.band;omega
  exact ⟨h.cu,h.un,l ▸ lt_of_lt_of_le (Nat.succ_pos _) h.fee⟩

theorem fee_zero (p : 0 < k) : j=0 := by
  have f := h.fee
  have s := h.d.cap (h.higher p)
  rw [show k=1 from by have := h.band;omega,s] at f
  omega

theorem up_cap : Score.cap (D 1) u k j 1=0 := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h.band) with a|a
  · rw [h.fee_zero (by omega),a]
    rfl
  unfold Score.cap;split_ifs <;> omega

theorem next_ok : (D.copy c u k j).Valid 2 (fresh n c u) :=
  h.d.ok.copy h.cu h.un h.band h.fee

theorem tier (e : Star D n x y) :
    Score.branch (D 0) c k 0 x ↔ Score.branch (D 0) c k 0 y := by
  have w := h.d.rise e
  by_cases p : D 0 c c ≤ D 0 x y
  · exact h.d.low.branch_iff e.lt.le e.last p
  rw [h.d.full e] at p
  apply iff_of_false
  · rintro ⟨_,l,z⟩
    rcases l.lt_or_eq with w|rfl
    · exact p (z.trans (h.d.low.strict w (e.lt.trans e.last)).le)
    exact p le_rfl
  rintro ⟨_,l,z⟩
  rcases l.lt_or_eq with m|rfl
  · have := h.d.low.strict m e.last
    omega
  exact h.live.ne' (h.d.leaf e e.lt le_rfl h.cu.le h.cu h.un)
end Pay

#print axioms Pay.tier
end GapStudy.GapNext.Leaf

