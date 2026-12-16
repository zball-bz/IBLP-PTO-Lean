import GapNext.LeafUniform

/-! The word (1,3,4) itself is not isolated. Every member of its actual
fundamental sequence is isolated, including for a nontrivial number of copies. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace NativeY
open OneY OneY.Numeric Native Native.Blocks
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

def three : ZeroY.Expr := ⟨[1,3,4],by simp [ZeroY.Legal]⟩
def word3 : GeneratedExpr := ⟨three,3,OneY.Star.B_path.trans (path_take OneY.Star.B 3)⟩

theorem shallow_of_path {v t : ZeroY.Expr} (h : Native.Shallow 2 v) (e : ExpansionPath v t) :
    Native.Shallow 2 t := by
  induction e with
  | refl => exact h
  | tail _ n ih => exact ih.expand n

theorem shallow {t : ZeroY.Expr} (e : ExpansionPath (.seed 3) t) (z : t ≠ .seed 3) :
    Native.Shallow 2 t := by
  obtain ⟨v,h,p⟩ := e.eq_or_first_step.resolve_left z
  obtain ⟨_,n,rfl⟩ := step_iff_nonempty.mp h
  exact shallow_of_path (Native.power_shallow 2 n) p

theorem shallow3 : Native.Shallow 2 three :=
  shallow (OneY.Star.B_path.trans (path_take OneY.Star.B 3))
    (fun e => absurd (congrArg (fun t => t.values.length) e) (by decide))

theorem bad3 : BadAt (word three) 0 0 2 1 := ⟨rfl,rfl⟩

theorem root3 : findBadRoot three.values three.legal 2 = some ⟨0,0,1⟩ := by rfl

abbrev table (n : ℕ) := scores (word (expand three n))
abbrev cols (n : ℕ) := (expand three n).values.length

theorem no_others (l : 0 < x) (p : x < y) (v : y < cols n) : table n i x y=0 := by
  rw [table,paid_score (t:=three) rfl bad3 root3 n v]
  let b := y-1
  have e : y = 1+offset 1 2 b := by simp [offset,b];omega
  rw [e]
  have j := early_bound bad3 i b (p:=x) l (p.trans_eq e)
  have z : Score.cap (raised (scores (word three) i) 1 2 0 i b) 2 0 0 i=0 := by
    unfold Score.cap;split_ifs <;> omega
  rw [z,Nat.zero_min] at j
  exact Nat.eq_zero_of_le_zero j

theorem rises (l : 0 < y) (v : y < cols n) : table n 0 y y = 2 := by
  rw [table,paid_score (t:=three) rfl bad3 root3 n v]
  let b := y-1
  have e : y = 1+offset 1 2 b := by simp [offset,b];omega
  rw [e,within bad3 0 b le_rfl le_rfl (by decide),raised_above _ le_rfl]
  rfl

theorem root_score (v : 0 < cols n) (l : i < 2) : table n i 0 0=1 := by
  rw [table,paid_score (t:=three) rfl bad3 root3 n v,
    Blocks.first bad3 _ le_rfl (by decide)]
  rcases (show i=0 ∨ i=1 from by omega) with rfl|rfl <;> rfl

theorem diagram3 (n : ℕ) : Diagram (cols n) (table n) := by
  have w : (table n).Valid 2 (cols n) := scores_valid _ _ _
  have hub {x y} (s : Star (table n) (cols n) x y) : x=0 :=
    Nat.eq_zero_of_not_pos fun g => s.hit.ne' (no_others g s.lt s.last)
  refine ⟨w,?_,?_,?_⟩
  · intro x y s
    obtain rfl := hub s
    exact le_antisymm ((w.layer (by decide : 1<2)).bound s.lt s.last |>.trans_eq
      (root_score (s.lt.trans s.last) (by decide))) s.hit
  · intro x y s
    obtain rfl := hub s
    rw [rises s.lt s.last,root_score (s.lt.trans s.last) (by decide)]
  intro x y s a b p _ _ q z
  exact no_others (Nat.zero_le x |>.trans_lt p) q z

#print axioms diagram3
end NativeY
end GapStudy.GapNext.Leaf

