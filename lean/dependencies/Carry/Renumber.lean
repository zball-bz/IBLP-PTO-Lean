import Carry.Relax

/-! Adding the fixed part to a table with uniform shifts. -/
namespace OneY.PairPTO.Window.Relax
open Ordinal
variable {r H n m c u k j i x y t p : ℕ} {D E : Scores} {M : Prices}

def send (r H i t : ℕ) := if i<r then H+t else t

theorem Above.mark (a : Above r H n D M) (hi : i<r+1) (xy : x≤y) (yn : y<n)
    (h : t<D i x y) : send r H i t<M i (H+x) (H+y) := by
  rcases xy.eq_or_lt with e|e
  · subst y
    rw [(a.localTable.layer hi).diag (by omega : H+x<H+n)]
    unfold send
    split
    · next z =>
      have v := a.diag z yn h
      rw [(a.localTable.layer hi).diag (by omega : H+x<H+n)] at v
      exact v
    next z =>
      have ir : i=r := by omega
      subst i
      have := a.dia x yn
      omega
  exact a.reads hi e yn h

def row (r c u i : ℕ) (D : Scores) : Price :=
  if i<r then fun x y => Price.liftPrice c u (D i x y) else D i

theorem Above.lift (a : Above r H n D M) (hi : i<r+1) (xy : x≤y) (yn : y<n)
    (h : t<row r c u i D x y) :
    send r H i t < Price.liftPrice (H+c) (H+u) (M i (H+x) (H+y)) := by
  unfold row at h
  by_cases l : i<r
  · rw [if_pos l] at h
    have ne : 0<D i x y := by unfold Price.liftPrice at h;split_ifs at h <;> omega
    have g := a.whole l xy yn ne
    have v := Price.liftPrice_mono (c:=H+c) (u:=H+u) g
    unfold send;rw [if_pos l]
    apply lt_of_lt_of_le _ v
    unfold Price.liftPrice at *
    split_ifs at * <;> omega
  rw [if_neg l] at h
  have g := a.mark hi xy yn h
  exact g.trans_le (by unfold Price.liftPrice;split <;> omega)

theorem Above.read_copy (a : Above r H n D M) (ki : k<r+1) (cu : c<u)
    (un : u<n) (hi : i<r+1) (xy : x≤y) (yn : y<n+(u-c))
    (h : t<update r D c u k j i x y) :
    send r H i t < Prices.copy M (H+c) (H+u) k (send r H k j) i (H+x) (H+y) := by
  have obs : update r D c u k j i x y =
      if y<u then D i x y else if x<c then D i x (y-(u-c)) else
      if x<u then min (min (Prices.cap k j u i) (D i x u)) (row r c u i D c (y-(u-c)))
      else row r c u i D (x-(u-c)) (y-(u-c)) := by
    unfold update row
    by_cases ir : i<r
    · rw [if_pos ir,if_pos ir];rfl
    have k0 : k≤ i := by omega
    rw [if_neg ir,if_neg ir]
    unfold Scores.copy Score.copy Score.seam
    simp only [Score.updated_above k0,Score.cap,Prices.cap,if_neg (not_lt_of_ge k0)]
  rw [obs] at h
  unfold Prices.copy Price.copy
  simp only [Nat.add_lt_add_iff_left]
  by_cases e : y<u
  · rw [if_pos e] at h ⊢
    exact a.mark hi xy (by omega) h
  rw [if_neg e] at h ⊢
  have dy : H+y-(H+u-(H+c))=H+(y-(u-c)) := by omega
  rw [dy]
  by_cases l : x<c
  · rw [if_pos l] at h ⊢
    exact a.mark hi (by omega) (by omega) h
  rw [if_neg l] at h ⊢
  by_cases v : x<u
  · rw [if_pos v] at h ⊢
    obtain ⟨⟨cap,xu⟩,old⟩ := lt_min_iff.mp h |>.imp_left lt_min_iff.mp
    have piece : send r H i t < Prices.cap k (send r H k j) (H+u) i := by
      unfold send Prices.cap at *
      split_ifs at * <;> omega
    exact lt_min (lt_min piece (a.mark hi v.le un xu))
      (a.lift hi (by omega : c≤y-(u-c)) (by omega) old)
  rw [if_neg v] at h ⊢
  rw [show H+x-(H+u-(H+c))=H+(x-(u-c)) by omega]
  exact a.lift hi (by omega : x-(u-c)≤y-(u-c)) (by omega) h

theorem Above.fire (a : Above r (H+1) n D M) (ki : k<r+1) (cu : c<u)
    (un : u<n) (pay : j+1≤D k c u) :
    let p := send r (H+1) k j
    Admits r H k p ∧ p+1≤M k (H+1+c) (H+1+u) ∧
    Above r (H+1) (n+(u-c)) (update r D c u k j)
      (Prices.copy M (H+1+c) (H+1+u) k p) := by
  obtain ⟨_,b⟩ := a.payment ki cu un pay
  have active : Admits r H k (send r (H+1) k j) := by
    refine ⟨ki,?_⟩
    rcases (Nat.le_of_lt_succ ki).eq_or_lt with w|w
    · subst k;right;unfold send;rw [if_neg (Nat.lt_irrefl _)]
      have := a.top cu un;omega
    exact .inl w
  obtain ⟨h,d⟩ := top_bound (H:=H) (fun l y => Nat.le_of_lt_succ (a.top l y))
    a.dia cu un ki pay
  have v := a.localTable.copy (by omega : H+1+c<H+1+u)
    (by omega : H+1+u<H+1+n) ki b
  rw [show H+1+n+(H+1+u-(H+1+c))=H+1+(n+(u-c)) by omega] at v
  refine ⟨active,b,v,fun l y => Nat.lt_succ_of_le (h l y),d,?_,?_⟩
  · exact fun x y z g => a.read_copy ki cu un x y.le z g
  intro i x t ir l e
  have r0 := a.read_copy ki cu un (i:=i) (by omega) le_rfl l e
  rwa [send,if_pos ir] at r0

#print axioms Above.fire
end OneY.PairPTO.Window.Relax
