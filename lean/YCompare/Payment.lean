import YCompare.Intervals

/-! Local ordinal update at an arbitrary zero-row payment. The right
copy of a cut keeps the old budget. The left copy is smaller because
it loses at least the old endpoint. -/
namespace YCompare.Meter
open OneY.PairPTO Ordinal
open scoped Ordinal
noncomputable section
variable {w : Weight} {n c u x y i : ℕ} {D : Scores}

def left (D : Scores) (w : Weight) (c u : ℕ) := ω ^ total (charge D w c) u

def moved (D : Scores) (w : Weight) (c u : ℕ) : Weight := fun z =>
  if z < u then (if z=c then left D w c u else w z) else w (z-(u-c))

def shift (D : Scores) (c u : ℕ) := D.copy c u 0 0

theorem moved_pre (cu : c < u) (h : i < c) : moved D w c u i=w i := by
  rw [moved,if_pos (h.trans cu),if_neg h.ne]

theorem moved_post (cu : c < u) (h : c ≤ i) : moved D w c u (i+(u-c))=w i := by
  rw [moved,if_neg (by omega),Nat.add_sub_cancel]

theorem ignored (s : Safe D n w) (a : Interval D n) (cu : c < u) (un : u<n)
    (p : 0<D 0 c u) (ci : c ≤ i) (iu : i<u) :
    moved D w c u i + w c = w c := by
  have d := strict (charge D w c) un (by rw [charge,if_pos ⟨cu,p⟩]; exact s.pos un)
  have small : moved D w c u i < ω ^ total (charge D w c) n := by
    rw [moved,if_pos iu]
    rcases ci.eq_or_lt with rfl|l
    · rw [if_pos rfl]
      exact (isNormal_opow one_lt_omega0).strictMono d
    rw [if_neg l.ne']
    have v := lower (charge D w c) iu
    rw [charge,if_pos ⟨l,a.through cu un p ci iu.le⟩] at v
    exact ((v.trans_lt d).trans_le ((isNormal_opow one_lt_omega0).strictMono.le_apply))
  exact add_of_omega0_opow_le small (s c (cu.trans un))

theorem cost_copy (s : Safe D n w) (a : Interval D n) (cu : c < u) (un : u<n)
    (p : 0<D 0 c u) : total (moved D w c u) (n+(u-c))=total w n :=
  absorb cu un (fun _ l => moved_pre cu l) (fun _ h _ => moved_post cu h)
    (fun _ => ignored s a cu un p)

theorem early (s : Safe D n w) (a : Interval D n) (cu : c < u) (un : u<n)
    (p : 0<D 0 c u) (xc : x < c) :
    total (charge (shift D c u) (moved D w c u) x) (n+(u-c))=total (charge D w x) n := by
  apply absorb cu un
  · intro i l
    simp only [charge,shift,score_copy,if_pos (l.trans cu),moved_pre cu l]
  · intro i l _
    simp only [charge,shift,score_copy,if_neg (show ¬i+(u-c)<u by omega),
      if_pos xc, Nat.add_sub_cancel,moved_post cu l,
      show x < i by omega,show x < i+(u-c) by omega,true_and]
  intro i l h
  rw [charge,charge,shift,score_copy,if_pos h]
  by_cases e : x < i ∧ 0<D 0 x i
  · have d := a.through cu un p l h.le
    have q := (a.valid.layer (by decide : 0<1)).same_le xc.le l (h.trans un)
    have reach : 0<D 0 x c := by omega
    rw [if_pos e,if_pos ⟨xc,reach⟩]
    exact ignored s a cu un p l h
  rw [if_neg e,zero_add]

theorem late (D : Scores) (w : Weight) (cu : c < u) (un : u<n) (cx : c ≤ x) :
    total (charge (shift D c u) (moved D w c u) (x+(u-c))) (n+(u-c))=total (charge D w x) n := by
  apply absorb cu un
  · intro i l
    rw [charge,charge,if_neg (fun z => (by omega : ¬x+(u-c) < i) z.1),
      if_neg (fun z => (by omega : ¬x < i) z.1)]
  · intro i l _
    simp only [charge,shift,score_copy,if_neg (show ¬i+(u-c)<u by omega),
      if_neg (show ¬x+(u-c) < c by omega),if_neg (show ¬x+(u-c)<u by omega),
      Nat.add_sub_cancel,moved_post cu l, Nat.add_lt_add_iff_right]
  intro i _ h
  rw [charge,if_neg (fun z => (by omega : ¬x+(u-c) < i) z.1),zero_add]

theorem left_piece (D : Scores) (w : Weight) (un : u<n) (cx : c ≤ x) (xu : x<u) :
    total (charge (shift D c u) (moved D w c u) x) (n+(u-c))=total (charge D w x) u := by
  let f := charge (shift D c u) (moved D w c u) x
  have low : total f u=total (charge D w x) u := by
    apply congr_total
    intro i l
    have g : shift D c u 0 x i=D 0 x i := by rw [shift,score_copy,if_pos l]
    dsimp only [f,charge]
    rw [g]
    split
    · next q => rw [moved,if_pos l,if_neg (by omega)]
    rfl
  have high (m : ℕ) (l : u≤m) : total f m=total f u := by
    induction l with
    | refl => rfl
    | @step i li ih =>
      have z : f i=0 := by
        dsimp only [f,charge]
        rw [shift,score_copy,if_neg (Nat.not_lt.mpr li),if_neg (Nat.not_lt.mpr cx),if_pos xu,if_neg (by omega)]
      rw [total,ih,z,add_zero]
  exact (high _ (by omega)).trans low

theorem Safe.copy (s : Safe D n w) (a : Interval D n) (cu : c < u) (un : u<n)
    (p : 0<D 0 c u) : Safe (shift D c u) (n+(u-c)) (moved D w c u) := by
  intro x l
  by_cases h : x < c
  · rw [early s a cu un p h,moved_pre cu h]
    exact s x (by omega)
  by_cases t : x<u
  · rw [left_piece D w un (by omega) t,moved,if_pos t]
    split
    · next e => subst x; exact le_rfl
    exact (opow_le_opow_right omega0_pos ((increasing _) un.le)).trans (s x (by omega))
  obtain ⟨i,rfl,ci,m⟩ : ∃ i, x=i+(u-c) ∧ c ≤ i ∧ i<n := ⟨x-(u-c),by omega,by omega,by omega⟩
  rw [late D w cu un ci,moved_post cu ci]
  exact s _ m

#print axioms Safe.copy
#print axioms cost_copy
end
end YCompare.Meter
