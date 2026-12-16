import Carry.Disagree

/-!
The extra baseline is used only on moving bands. On the public band an
unshifted payment suffices. This saves one unit of top score, which
can be used to make all of the auxiliary columns during preparation.
-/
namespace OneY.PairPTO.Window.Relax.Narrow
open Ordinal
variable {r H n m c u k j i x y t p a b : ℕ} {D E : Scores} {M : Prices}

def fee (r i v : ℕ) := if i<r then v+1 else v

def readAt (r H i v : ℕ) := fee r i (clip r H i v)

def Holds (r H n : ℕ) (M : Prices) (D : Scores) :=
  ∀ {i x y}, i<r+1 → x≤y → y<n → (i=0 ∨ 0<M i x y) →
    readAt r H i (M i x y) ≤ D i (x+1) (y+1)

theorem raise_read (gate : H≤c) (v : readAt r H i a≤b) :
    readAt r H i (Price.liftPrice c u a) ≤
      if i<r then Price.liftPrice (c+1) (u+1) b else b := by
  unfold readAt fee clip Price.liftPrice at *
  split_ifs at * <;> omega

theorem cap_read (hi : i≤k) (hk : k≤r) :
    readAt r H i (Prices.cap k p u i) ≤
    (if i<r then Prices.cap k (fee r k p) (u+1) i else Score.cap (D i) (u+1) k (fee r k p) i) := by
  unfold readAt fee clip Prices.cap Score.cap
  split_ifs <;> omega

theorem preserve (w : Holds r H n M D) (gate : H≤c) (cu : c<u)
    (un : u<n) (hk : k<r+1) :
    Holds r H (n+(u-c)) (Prices.copy M c u k p) (update r D (c+1) (u+1) k (fee r k p)) := by
  intro i x y hi xy yn h
  let up := fun a b => if i<r then Price.liftPrice (c+1) (u+1) ((D i) a b) else D i a b
  let q := if i<r then Prices.cap k (fee r k p) (u+1) i else Score.cap (D i) (u+1) k (fee r k p) i
  have read (a b) (ab : a≤b) (bn : b<n) (pos : i=0 ∨ 0<Price.liftPrice c u (M i a b)) :
      readAt r H i (Price.liftPrice c u (M i a b)) ≤ up (a+1) (b+1) :=
    raise_read gate (w hi ab bn (pos.imp_right lift_pos))
  have eq : update r D (c+1) (u+1) k (fee r k p) i (x+1) (y+1) =
      if y<u then D i (x+1) (y+1) else if x<c then D i (x+1) (y-(u-c)+1)
      else if x<u then min (min q (D i (x+1) (u+1))) (up (c+1) (y-(u-c)+1))
      else up (x-(u-c)+1) (y-(u-c)+1) := by
    have ar (a) (ua : u≤a) : a+1-(u+1-(c+1))=a-(u-c)+1 := by omega
    have ah : ¬i<r → k≤ i := by omega
    unfold update up q Prices.copy Scores.copy Score.copy Price.copy Price.seam Score.seam
    by_cases l : i<r
    · simp only [if_pos l,Nat.succ_lt_succ_iff]
      split_ifs <;> first | rfl | rw [ar _ (by omega)]; try rw [ar _ (by omega)]
    simp only [if_neg l,Nat.succ_lt_succ_iff,Score.updated_above (ah l)]
    split_ifs <;> first | rfl | rw [ar _ (by omega)]; try rw [ar _ (by omega)]
  rw [eq]
  unfold Prices.copy Price.copy at h ⊢
  by_cases yu : y<u
  · simp only [if_pos yu] at h ⊢;exact w hi xy (yu.trans un) h
  simp only [if_neg yu] at h ⊢
  by_cases xc : x<c
  · simp only [if_pos xc] at h ⊢;exact w hi (by omega) (by omega) h
  simp only [if_neg xc] at h ⊢
  by_cases xu : x<u
  · simp only [if_pos xu] at h ⊢
    unfold Price.seam at h ⊢
    have z : i≤k := by
      by_contra! d
      unfold Prices.cap at h;split_ifs at h <;> omega
    have a : readAt r H i (Prices.cap k p u i) ≤ q := cap_read z (by omega)
    have b := w hi xu.le un (by omega : i=0 ∨ 0<M i x u)
    have v := read c (y-(u-c)) (by omega) (by omega) (by omega)
    unfold readAt fee clip at *
    split_ifs at * <;> omega
  simp only [if_neg xu] at h ⊢
  exact read _ _ (by omega) (by omega) h

#print axioms preserve
end OneY.PairPTO.Window.Relax.Narrow
