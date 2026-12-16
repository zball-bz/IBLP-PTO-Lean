import Carry.Floor

/-! Embed a mixed window into the modified round order. There are two
extra columns: a fixed first column providing one unit of slack and a
renewable last column. -/
namespace OneY.PairPTO.Window.Relax
open Ordinal
variable {r H n m c u k j i x y t p a b : ℕ} {D E : Scores} {M : Prices}

def clip (r H i v : ℕ) := if i<r then v else min H v

def Holds (r H n : ℕ) (M : Prices) (D : Scores) :=
  ∀ {i x y}, i<r+1 → x≤y → y<n → (i=0 ∨ 0<M i x y) →
    clip r H i (M i x y)+1 ≤ D i (x+1) (y+1)

theorem initial (r H n : ℕ) : Holds r H n Prices.full Scores.initial := by
  intro i x y _ _ _ _
  unfold clip Prices.full Scores.initial
  split <;> omega

theorem raise_read (gate : H≤c) (v : clip r H i a+1≤b) :
    clip r H i (Price.liftPrice c u a)+1 ≤
      if i<r then Price.liftPrice (c+1) (u+1) b else b := by
  unfold clip Price.liftPrice at *
  split_ifs at * <;> omega

theorem lift_pos (a : 0<Price.liftPrice c u b) : 0<b := by
  unfold Price.liftPrice at a;split at a <;> omega

theorem cap_read (hi : i≤k) (hk : k≤r) :
    clip r H i (Prices.cap k p u i) + 1 ≤
    (if i<r then Prices.cap k (p+1) (u+1) i else Score.cap (D i) (u+1) k (p+1) i) := by
  unfold clip Prices.cap Score.cap
  split_ifs <;> omega

theorem preserve (w : Holds r H n M D) (gate : H≤c) (cu : c<u)
    (un : u<n) (hk : k<r+1) :
    Holds r H (n+(u-c)) (Prices.copy M c u k p) (update r D (c+1) (u+1) k (p+1)) := by
  intro i x y hi xy yn h
  let up := fun a b => if i<r then Price.liftPrice (c+1) (u+1) ((D i) a b) else D i a b
  let q := if i<r then Prices.cap k (p+1) (u+1) i else Score.cap (D i) (u+1) k (p+1) i
  have read (a b) (ab : a≤b) (bn : b<n) (pos : i=0 ∨ 0<Price.liftPrice c u (M i a b)) :
      clip r H i (Price.liftPrice c u (M i a b))+1 ≤ up (a+1) (b+1) :=
    raise_read gate (w hi ab bn (pos.imp_right lift_pos))
  have eq : update r D (c+1) (u+1) k (p+1) i (x+1) (y+1) =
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
    have a : clip r H i (Prices.cap k p u i)+1 ≤ q := cap_read z (by omega)
    have b := w hi xu.le un (by omega : i=0 ∨ 0<M i x u)
    have v := read c (y-(u-c)) (by omega) (by omega) (by omega)
    unfold clip at *
    split_ifs at * <;> omega
  simp only [if_neg xu] at h ⊢
  exact read _ _ (by omega) (by omega) h

theorem keep {y} (_cu : c<u) (yn : y<u) :
    update r D c u k j i x y=D i x y := by
  unfold update;split
  · exact Price.copy_internal yn
  exact Score.copy_internal yn

theorem old_positive {x y} (cu : c<u) (xy : x≤y) (pay : 0<D 0 x y) :
    0<update r D c u k j 0 (Price.old c u x) (Price.old c u y) := by
  unfold update
  split
  · unfold Prices.copy Price.copy Price.old
    split_ifs <;> try omega
    all_goals simp only [Nat.add_sub_cancel,Price.liftPrice]; first | exact pay | split <;> omega
  rw [Scores.copy,Score.copy_old cu xy]
  exact pay.trans_le Score.updated_ge

theorem reset (r : ℕ) (cy : y<c) (cn : c<n) (e : 0<D 0 c n) (h : 0<D 0 y c) :
    ∃ E, round r (n+1) D (n+1) E ∧
     (∀ i x y, y<n → E i x y=D i x y) ∧ 0<E 0 y n := by
  have prep := Prep.one cn (Nat.lt_succ_self _) (show 0<r+1 by omega) (show 0+1≤D 0 c n from e)
  refine ⟨_,⟨_,_,_,prep,by omega,rfl⟩,fun _ _ _ hy => keep cn hy,?_⟩
  have a := old_positive (r:=r) (k:=0) (j:=0) cn cy.le h
  rwa [Price.old_of_lt cy,Price.old_cut cn] at a

#print axioms preserve
end OneY.PairPTO.Window.Relax
