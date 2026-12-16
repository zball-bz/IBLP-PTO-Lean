import Carry.Tight

/-! The entries of a reading list are exactly the full ancestors
of its column. This characterization uses only the new table. -/
namespace OneY.PairPTO.Window.Stamp
open Score
open Price (old old_of_lt old_of_ge old_cut liftPrice old_strict old_lt)
variable {r n c u k j i x y t p g : ℕ} {D : Score} {M F : Price} {B : ℕ → ℕ → ℕ}

theorem follow (v : Price.Valid M n) (xy : x≤y) (yg : y≤g) (gn : g<n)
    (a : M x y=x+1) (b : M y g=y+1) : M x g=x+1 := by
  have c := v.same_le xy yg gn
  have d := v.bound_le (xy.trans yg) gn
  omega

theorem Chart.old_full (v : Price.Valid M n) (C : Chart r 0 n i D M B) (ir : i<r)
    (q : Valid D n) (xy : x≤y) (hy : y<n) (p : D x x≤D x y) : M x y=x+1 := by
  have xn := xy.trans_lt hy
  have z := q.diag xn
  have e := C.pays xy hy (show D x x-1<D x y by omega)
  have b := v.bound_le xy hy
  rw [C.diag ir xn (show D x x-1+1=D x x by omega)] at e
  simp only [Visible,Nat.zero_add] at e
  omega

theorem copy_parent (w : Tight r n i D M B) (v : Valid D n) (m : Price.Valid M n)
    (ir : i<r) (a : c<u) (hu : u<n) (ok : Allowed D c u k j i)
    (cut : min (Prices.cap k p u i) (c+1)≤M c u)
    (hx : x<n+(u-c)) (ht : t<Score.copy D c u k j i x x) :
    let z := put D 0 c u k i B x t
    Price.copy M c u (Prices.cap k p u i) z x=z+1 := by
  have cv := m.copy a hu cut
  rcases side a hx with l|⟨z,hz,rfl⟩
  · rw [copy_internal l] at ht
    simp only [put,if_pos l,Price.copy_internal l]
    exact w.parent (l.trans hu) ht
  let N := Price.copy M c u (Prices.cap k p u i)
  have prior (q) (e : q<D z z) :
      N (old c u (B z q)) (old c u z)=old c u (B z q)+1 := by
    have b := w.room hz e
    rw [Nat.zero_add] at b
    rw [show N = Price.copy M c u (Prices.cap k p u i) from rfl,m.copy_old a b hz,
        w.parent hz e,Price.liftPrice_succ]
  rw [Score.copy_old a le_rfl] at ht
  simp only [w.put_at_old a hu ht]
  by_cases d : branch D c k i z
  · rw [changed d,Nat.zero_add,Nat.zero_add]
    have q := v.strict a hu
    rw [ok.1 d.1] at q
    rw [updated,if_pos ⟨d,line d hz v⟩] at ht
    split
    · next l =>
      have l0 := w.room hu l
      rw [Nat.zero_add] at l0
      have c0 := w.old_full m ir v d.2.1 hz d.2.2
      have cap : Prices.cap k p u i=u := if_pos d.1
      have cu : N (old c u c) (old c u z)=old c u c+1 := by
        unfold N
        rw [m.copy_old a d.2.1 hz,c0,Price.liftPrice_succ]
      have xc : old c u c≤old c u z :=
        d.2.1.eq_or_lt.elim (fun e => (congrArg (old c u) e).le) (fun e => (old_strict e).le)
      have top : N (B u t) (old c u c) = B u t+1 := by
        rcases l0.eq_or_lt with e|e
        · rw [old_cut a,e];exact cv.diag (by omega)
        have f := m.template a hu cut e (w.parent hu l).ge (by omega)
        have g := cv.bound (e.trans_eq (old_cut a).symm) (by rw [old_cut a];omega)
        exact f.antisymm' g
      exact follow cv (l0.trans_eq (old_cut a).symm) xc (old_lt hz) top cu
    exact prior _ (by omega)
  rw [plain d,Nat.zero_add,Nat.zero_add]
  rw [updated,if_neg (fun a => d a.1)] at ht
  exact prior _ ht

theorem cutoff (w : Tight r n i D M B) (v : Valid D n) (m : Price.Valid M n)
    (ir : i<r) (a : c<u) (hu : u<n) (ok : Allowed D c u k j i)
    (pay : i=k → B c j=p) : min (Prices.cap k p u i) (c+1) ≤ M c u := by
  unfold Prices.cap
  split
  · next lo =>
    rw [w.old_full m ir v a.le hu (ok.1 lo).ge];omega
  split
  · next same =>
    have b := w.pays a.le hu (ok.2 same)
    simp only [Visible,Nat.zero_add,pay same] at b
    omega
  omega

#print axioms copy_parent
end OneY.PairPTO.Window.Stamp
