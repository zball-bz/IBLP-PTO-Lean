import Carry.Interleave

/-!
The last column is the only column at which a strict top score of
H+1 can occur in a script starting at width H+2. After discarding
it the new state is dominated by a uniform cap, at any new width.
-/
namespace OneY.PairPTO.Window.Relax.Cap
open Ordinal Priority
variable {r H n m c u k i x y p l : ℕ} {D E : Scores} {g : Bool}

def seed (r H : ℕ) : Scores := fun i x y =>
  if i<r then x+1 else min (x+1) (if x=y then H+1 else H)

def Limit (r H n : ℕ) (D : Scores) :=
  ∀ ⦃x y⦄, x≤y → y<n → D r x y ≤ (if x=y then H+1 else H) + (if y+1=n then 1 else 0)

theorem initial (r H : ℕ) : Limit r H (H+2) Scores.initial := by
  intro x y xy yn
  unfold Scores.initial
  split_ifs <;> omega

theorem Limit.next (a : Limit r H n D) (cu : c<u) (un : u<n)
    (hk : k≤r) (w : p+1≤D k c u) :
    Limit r H (n+(u-c)) (update r D c u k p) := by
  intro x y xy yn
  rw [formula le_rfl hk]
  split
  · next e =>
    have b := a xy (e.trans un)
    split_ifs at * <;> omega
  split
  · have b := a (x:=x) (y:=y-(u-c)) (by omega) (by omega)
    split_ifs at * <;> omega
  split
  · next f =>
    have cap : Prices.cap k p u r ≤ H := by
      unfold Prices.cap
      rw [if_neg (by omega : ¬r<k)]
      split
      · next e =>
        subst k
        have b := a cu.le un
        split_ifs at * <;> omega
      omega
    exact min_le_of_left_le (min_le_of_left_le (cap.trans (by split_ifs <;> omega)))
  have b := a (x:=x-(u-c)) (y:=y-(u-c)) (by omega) (by omega)
  simp only [row,if_neg (Nat.lt_irrefl _)]
  split_ifs at * <;> omega

theorem seed_small (r H n : ℕ) : Small r n (seed r H) := by
  intro i x y hi a b
  unfold seed;split <;> omega

theorem Control (h : Script g false r (H+2) Scores.initial n D) :
    Small r n D ∧ Limit r H n D := by
  induction h with
  | refl => exact ⟨fun _ _ _ _ _ _ => le_rfl,initial _ _⟩
  | more _ cu un a _ ih =>
    exact ⟨ih.1.next cu un a.1,ih.2.next cu un a.1 a.2.1⟩

theorem after {y} (h : plays g false r y (start (H+2))) :
    Small r y.1 y.2 ∧ Below r y.1 y.2 (seed r H) := by
  obtain ⟨_,t,l⟩ := h
  change Script g false r (H+2) Scores.initial _ _ at t
  obtain ⟨s,b⟩ := Control t
  refine ⟨fun _ _ _ a p q => s a p (q.trans l),?_⟩
  intro i x z hi xz zn
  have e := s hi xz (zn.trans l)
  by_cases ir : i<r
  · simpa [seed,ir] using e
  obtain rfl : i=r := by omega
  have bound := b xz (zn.trans l)
  simp only [seed,if_neg (Nat.lt_irrefl _)]
  split_ifs at * <;> omega

def Good (r H c : ℕ) (D : Scores) :=
  Narrow.Crown r H c D ∧ ∀ x, x<c+2 → min (x+1) (H+1) ≤ D r x x

theorem Good.next (a : Good r H c D) :
    Good r H (c+1) (update r D c (c+1) r H) := by
  refine ⟨a.1.later,?_⟩
  intro x h
  rw [formula le_rfl le_rfl]
  split
  · exact a.2 _ (by omega)
  simp only [row,if_neg (Nat.lt_irrefl _)]
  have := a.1.early
  have e := a.2 (x-(c+1-c)) (by omega)
  split_ifs <;> omega

theorem build (g : Bool) (r H m : ℕ) :
    ∃ D, Script g false r (H+2) Scores.initial (H+m+2) D ∧ Good r H (H+m) D := by
  induction m with
  | zero => exact ⟨_,.refl,Narrow.root _ _,fun _ _ => min_le_left _ _⟩
  | succ m ih =>
    obtain ⟨D,t,w⟩ := ih
    have a : Ok g r D (H+m) (H+m+1) r H :=
      ⟨le_rfl,w.1.high,fun _ => .inl rfl⟩
    have s := Script.more t (Nat.lt_succ_self _) (Nat.lt_succ_self _) a (by simp)
    rw [show H+m+2+(H+m+1-(H+m))=H+(m+1)+2 by omega] at s
    exact ⟨_,s,w.next⟩

theorem simulate (r H n : ℕ) (g : Bool) :
    ∃ D, plays g false r (n,D) (start (H+2)) ∧ Small r n D ∧ Below r n (seed r H) D := by
  obtain ⟨D,t,w⟩ := build g r H n
  have h : plays g false r (n,D) (start (H+2)) := ⟨_,t,show n<H+n+2 by omega⟩
  refine ⟨_,h,(after h).1,?_⟩
  intro i x y hi xy yn
  have a := w.1.reads hi xy (by omega : y<H+n+2)
  unfold Narrow.floor at a
  unfold seed
  by_cases e : x=y
  · subst y
    have b := w.2 x (by omega)
    split_ifs at * <;> first | exact a | rw [show i=r by omega];omega
  split_ifs at * <;> omega

#print axioms after
#print axioms simulate
end OneY.PairPTO.Window.Relax.Cap
