import Carry.Parents

/-! No additional row can be read at a full ancestor after an exact
copy. This is the reverse implication missing from a one-sided chart. -/
namespace OneY.PairPTO.Window.Stamp
open Score
open Price (old old_of_ge)
variable {r n c u k j i x y t p : ℕ} {D : Score} {M : Price} {B : ℕ → ℕ → ℕ}

theorem Tight.on_seam (C : Tight r n i D M B) (ir : i<r) (v : Valid D n)
    (hk : k≤r) (a : c<u) (hu : u<n) (ok : Allowed D c u k j i)
    (pay : i=k → B c j=p) (xu : x<u) (cy : c≤y) (hy : y<n)
    (ht : t<D x x) (edge : B x t < Price.seam M c u (Prices.cap k p u i) x y) :
    t < Score.seam D c u k j i x y := by
  unfold Price.seam at edge
  obtain ⟨⟨low,prior⟩,later⟩ := lt_min_iff.mp edge |>.imp_left lt_min_iff.mp
  have f := C.exactRow xu.le hu ht prior
  have same := C.same xu.le hu f
  have lim := v.strict xu hu
  have small : t<Score.cap D u k j i := by
    unfold Score.cap Prices.cap at *
    by_cases h : i<k
    · rw [if_pos h];omega
    rw [if_neg h] at low ⊢
    by_cases e : i=k
    · rw [if_pos e] at low ⊢
      rw [← pay e,C.same a.le hu (ok.2 e),same] at low
      by_contra! big
      rcases big.eq_or_lt with q|q
      · exact low.ne (congrArg (B u) q.symm)
      exact (C.up hu q (f.trans lim)).not_ge low.le
    rw [if_neg e] at low;omega
  have reserve : t+1<D u u := Nat.lt_of_le_of_lt f lim
  have back := (C.relay v a hu ok pay small reserve).1
  have h := v.return_lt a hu ok xu
  have size : t<updated D c u k i c c := (lt_min small f).trans h
  rw [same,←back] at later
  exact lt_min (lt_min small f) (C.old ir hk v a hu ok cy hy size later)

theorem Tight.copy_read (C : Tight r n i D M B) (ir : i<r) (v : Valid D n)
    (w : Price.Valid M n) (hk : k≤r) (a : c<u) (hu : u<n)
    (ok : Allowed D c u k j i) (pay : i=k → B c j=p)
    (xy : x≤y) (hy : y<n+(u-c))
    (ht : t < Score.copy D c u k j i x x)
    (ed : put D 0 c u k i B x t < Price.copy M c u (Prices.cap k p u i) x y) :
    t < Score.copy D c u k j i x y := by
  by_cases e : y<u
  · have ex := xy.trans_lt e
    rw [copy_internal ex] at ht
    rw [put,if_pos ex,Price.copy_internal e] at ed
    rw [copy_internal e]
    exact C.exactRow xy (by omega) ht ed
  let Y := y-(u-c)
  have cy : c≤Y := by unfold Y;omega
  have yn : Y<n := by unfold Y;omega
  have oy : Price.old c u Y=y := by rw [old_of_ge cy];unfold Y;omega
  by_cases d : x<c ∨ u≤x
  · let X := if x<c then x else x-(u-c)
    have ox : Price.old c u X=x := by unfold X Price.old;split_ifs <;> omega
    have le : X≤Y := by unfold X Y;split_ifs <;> omega
    rw [←ox,copy_old a le_rfl] at ht
    rw [←ox,←oy,C.put_at_old a hu ht,w.copy_old a le yn] at ed
    rw [←ox,←oy,copy_old a le]
    exact C.old ir hk v a hu ok le yn ht ed
  have xu : x<u := by omega
  have cx : c≤x := by omega
  rw [copy_internal xu] at ht
  rw [put,if_pos xu,Price.copy,if_neg e,if_neg cx.not_gt,if_pos xu] at ed
  rw [←oy,copy_cross a cx xu cy]
  exact C.on_seam ir v hk a hu ok pay xu cy yn ht ed

theorem Tight.next (C : Tight r n i D M B) (ir : i<r) (v : Valid D n)
    (w : Price.Valid M n) (hk : k≤r) (a : c<u) (hu : u<n) (ok : Allowed D c u k j i)
    (pay : i=k → B c j=p) :
    let M' := Price.copy M c u (Prices.cap k p u i)
    Price.Valid M' (n+(u-c)) ∧ Tight r (n+(u-c)) i
      (Score.copy D c u k j i) M' (put D 0 c u k i B) := by
  have b := cutoff C v w ir a hu ok pay
  have z := C.toChart.copy v (show Price.Valid M (0+n) by simpa) hk a hu ok pay
  simp only [Nat.zero_add] at z
  exact ⟨w.copy a hu b,z,C.copy_read ir v w hk a hu ok pay,
    fun h t => copy_parent C v w ir a hu ok b h t⟩

#print axioms Tight.next
end OneY.PairPTO.Window.Stamp
