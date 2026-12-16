import OneY.PairPTO.Guard

/-!
# Commuting extra tail columns past a lower payment

An arbitrarily long run of full, unit-spaced columns may be present
before the lower preparation starts. Its first point is the last active
point. The equality below is imposed on all possible reserve lengths.
-/
namespace OneY.PairPTO.Two
open Scores
variable {D E : Score} {n i j k c u x y p : Nat}

def Match (n : Nat) (D E : Score) : Prop :=
  ∀ {x y}, x ≤ y → y < n → D x y = E x y

theorem agree_update (b : Match n D E) (cu : c<u) (un : u<n)
    (cx : c≤x) (xy : x≤y) (yn : y<n) :
    D.updated c u k i x y = E.updated c u k i x y := by
  have dc := b (Nat.le_refl c) (by omega)
  have start := b cx (by omega)
  have value := b xy yn
  have du := b (Nat.le_refl _) un
  unfold Score.updated Score.branch
  split <;> split <;> omega

theorem agree_copy (b : Match n D E) (cu : c<u) (un : u<n) :
    Match (n+(u-c)) (D.copy c u k j i) (E.copy c u k j i) := by
  intro x y xy yn
  unfold Score.copy
  split
  · exact b xy (by omega)
  split
  · exact b (by omega) (by omega)
  split
  · unfold Score.seam Score.cap
    rw [b (Nat.le_refl _) un,b (by omega : x ≤ u) un,
      agree_update b cu un (Nat.le_refl _) (by omega) (by omega : y-(u-c) < n)]
  · exact agree_update b cu un (by omega) (by omega) (by omega)

def Extra (p : Nat) (D E : Score) : Prop :=
  ∀ {x y}, x ≤ y → E x y = D (min x p) (min y p) + (x-p)

namespace Extra
theorem initial (p : Nat) : Extra p (Scores.initial i) (Scores.initial i) := by
  intro x y h
  unfold Scores.initial
  omega

theorem common (h : Extra p D E) : Match (p+1) D E := by
  intro x y xy yp
  rw [h xy,Nat.min_eq_left (by omega : x ≤ p),Nat.min_eq_left (by omega : y ≤ p)]
  omega

theorem long (h : Extra p D E) (xy : x ≤ y) (yp : p ≤ y) :
    E x y = D (min x p) p + (x-p) := by rw [h xy,Nat.min_eq_right yp]

theorem updated (h : Extra p D E) (v : D.Valid (p+1)) (cu : c<u) (up : u ≤ p)
    (cx : c≤x) (xy : x≤y) (py : p≤y) :
    E.updated c u k i x y = D.updated c u k i (min x p) p + (x-p) := by
  have cp : c ≤ p := by omega
  have d := h.common (Nat.le_refl c) (by omega)
  have e := h.common (Nat.le_refl u) (by omega)
  have beginx : E c x = D c (min x p) := by
    rw [h cx,Nat.min_eq_left cp];omega
  have g := h.long xy py
  have st : D c p < D p p := v.strict (by omega : c<p) (Nat.lt_succ_self p)
  unfold Score.updated Score.branch
  by_cases xp : x ≤ p
  · rw [Nat.min_eq_left xp] at beginx g
    simp only [Nat.min_eq_left xp]
    split <;> split <;> omega
  · rw [Nat.min_eq_right (by omega : p≤x)] at beginx g
    simp only [Nat.min_eq_right (by omega : p≤x)]
    split <;> split <;> omega

theorem copy (h : Extra p D E) (v : D.Valid (p+1)) (cu : c<u) (up : u ≤ p) :
    Extra (p+(u-c)) (D.copy c u k j i) (E.copy c u k j i) := by
  intro x y xy
  by_cases yp : y ≤ p+(u-c)
  · rw [Nat.min_eq_left yp,Nat.min_eq_left (by omega : x≤p+(u-c)),
      Nat.sub_eq_zero_of_le (by omega : x≤p+(u-c)),Nat.add_zero]
    exact (agree_copy h.common cu (by omega) xy (by omega)).symm
  rw [Nat.min_eq_right (by omega : p+(u-c) ≤ y)]
  have p' : p+(u-c)-(u-c)=p := Nat.add_sub_cancel _ _
  by_cases xu : x<u
  · rw [Nat.min_eq_left (by omega : x ≤ p+(u-c)),
      Nat.sub_eq_zero_of_le (by omega : x≤p+(u-c)),Nat.add_zero]
    simp only [Score.copy,if_neg (by omega : ¬ y<u),if_neg (by omega : ¬p+(u-c)<u),p',
      if_pos xu]
    split
    · rw [h.long (by omega : x≤y-(u-c)) (by omega),Nat.min_eq_left (by omega : x≤p),
        Nat.sub_eq_zero_of_le (by omega : x≤p),Nat.add_zero]
    · unfold Score.seam Score.cap
      rw [← h.common (Nat.le_refl u) (by omega),← h.common (Nat.le_of_lt xu) (by omega),
        h.updated v cu up (Nat.le_refl _) (by omega : c≤y-(u-c)) (by omega),
        Nat.min_eq_left (by omega : c≤p),Nat.sub_eq_zero_of_le (by omega : c≤p),Nat.add_zero]
  have a : ¬ min x (p+(u-c)) < u := by omega
  have b : ¬ min x (p+(u-c)) < c := by omega
  simp only [Score.copy,if_neg (by omega : ¬ y<u),if_neg (by omega : ¬p+(u-c)<u),p',
    if_neg xu, if_neg (by omega : ¬x<c), if_neg a,if_neg b]
  rw [h.updated v cu up (by omega : c ≤ x-(u-c)) (by omega : x-(u-c)≤y-(u-c)) (by omega),
    show min x (p+(u-c))-(u-c) = min (x-(u-c)) p by omega,
    show x-(u-c)-p = x-(p+(u-c)) by omega]

end Extra

/-- The rightmost pair. -/
structure EndPair (p : Nat) (D : Score) : Prop where
  full : D p (p+1) = D p p
  gap : D (p+1) (p+1) = D p p+1

namespace EndPair

theorem incoming (h : EndPair p D) (v : D.Valid (p+2)) (xp : x ≤ p) :
    D x (p+1) = D x p := by
  have a := v.same_le xp (by omega : p≤p+1) (Nat.lt_succ_self _)
  rcases Nat.eq_or_lt_of_le xp with e|l
  · subst x;exact h.full
  have s := v.strict l (by omega)
  have d := h.full
  omega

theorem step (h : EndPair p D) (v : D.Valid (p+2)) (cu : c<u) (hu : u<p+2) :
    EndPair (p+(u-c)) (D.copy c u k j i) := by
  have cp : c≤p := by omega
  have e : Price.old c u p = p+(u-c) := Price.old_of_ge cp
  have f : Price.old c u (p+1) = p+(u-c)+1 := by rw [Price.old_of_ge (by omega : c≤p+1)];omega
  have full : Score.Full D (p+2) p (p+1) :=
    ⟨Nat.le_succ _,Nat.lt_succ_self _,h.full⟩
  constructor
  · rw [← e,show Price.old c u p+1=Price.old c u (p+1) by omega]
    exact (full.copy_old cu).score
  · rw [← f,← e,Score.copy_old cu (Nat.le_refl _),Score.copy_old cu (Nat.le_refl _)]
    have inc := h.incoming v cp
    have ca := h.full
    have d := h.gap
    have b := v.bound_le cp (by omega)
    unfold Score.updated Score.branch
    have m : D c p ≤ D p p := by
      rcases Nat.eq_or_lt_of_le cp with eq|l
      · rw [eq];exact Nat.le_refl _
      exact Nat.le_of_lt (v.strict l (by omega))
    split <;> split <;> omega

theorem as_extra (h : EndPair p D) (v : D.Valid (p+2)) (l : i < k) :
    Extra (p+2) (D.copy p (p+1) k j i) (fun x y =>
      D (min x (p+1)) (min y (p+1)) + (x-(p+1))) := by
  intro x y xy
  dsimp only
  have gap := h.gap
  have full := h.full
  have cp := Nat.lt_succ_self p
  rcases Nat.lt_or_ge y (p+1) with yp|yp
  · rw [Nat.min_eq_left (by omega : x ≤ p+1),Nat.min_eq_left (by omega : x ≤ p+2),
      Nat.min_eq_left (by omega : y ≤ p+1), Nat.min_eq_left (by omega : y ≤ p+2),
      Score.copy_internal yp]
    omega
  have py : min y (p+2)-(p+1-p)=p ∨ min y (p+2)-(p+1-p)=p+1 := by omega
  rw [Nat.min_eq_right yp]
  rcases Nat.lt_trichotomy x p with lt | e | gt
  · rw [Nat.min_eq_left (by omega : x≤p+1),Nat.min_eq_left (by omega : x≤p+2),
      Score.copy, if_neg (by omega : ¬ min y (p+2) < p+1),if_pos lt]
    rcases py with z|z
    · rw [z,h.incoming v (Nat.le_of_lt lt)];omega
    · rw [z];omega
  · subst x
    rw [Nat.min_eq_left (Nat.le_succ p),Nat.min_eq_left (by omega : p≤p+2),
      Score.copy,if_neg (by omega : ¬min y (p+2)<p+1),if_neg (Nat.lt_irrefl _),if_pos cp]
    have ge := Score.updated_ge (D:=D) (c:=p) (u:=p+1) (k:=k) (i:=i)
      (x:=p) (y:=min y (p+2)-(p+1-p))
    rcases py with z|z <;> rw [z] at ge ⊢ <;> unfold Score.seam Score.cap <;> rw [if_pos l] <;> omega
  · rw [Nat.min_eq_right (by omega : p+1≤x),Score.copy,
      if_neg (by omega : ¬min y (p+2)<p+1), if_neg (by omega : ¬min x (p+2)<p),
      if_neg (by omega : ¬min x (p+2)<p+1)]
    have d : min x (p+2)-(p+1-p)=p ∨ min x (p+2)-(p+1-p)=p+1 := by omega
    rcases d with e|e <;> rcases py with z|z <;>
      rw [e,z] <;> unfold Score.updated Score.branch <;> split <;> omega

theorem extend (h : EndPair p D) (v : D.Valid (p+2)) (e : Extra (p+1) D E)
    (l : i < k) : Extra (p+2) (D.copy p (p+1) k j i) E := by
  intro x y xy
  rw [e xy]
  exact h.as_extra (j:=j) v l xy

end EndPair
#print axioms EndPair.extend
end OneY.PairPTO.Two
