import Carry.Compare

/-! Exactness of the moving row readings, in the coordinates with
zero fixed columns. We treat the common top level separately. -/
namespace OneY.PairPTO.Window.Stamp
open Score
open Price (old old_of_lt old_of_ge old_cut liftPrice)
variable {r n c u k j i x y t p : ℕ} {D : Score} {M : Price} {B : ℕ → ℕ → ℕ}

structure Tight (r n i : ℕ) (D : Score) (M : Price) (B : Price) : Prop
    extends Chart r 0 n i D M B where
  exactRow : ∀ {x y t}, x≤y → y<n → t<D x x → B x t < M x y → t<D x y
  parent : ∀ {x t}, x<n → t<D x x → M (B x t) x=B x t+1

theorem Tight.endAt (w : Tight r n i D M B) (ir : i<r) (h : x<n) (l : t+1=D x x) :
    B x t=x := by simpa using w.diag ir h l

theorem Tight.contains (w : Tight r n i D M B) (ir : i<r)
    (v : Valid D n) (l : x≤y) (yn : y<n) (h : M x y=x+1) :
    D x y=D x x := by
  have a := l.trans_lt yn
  have := v.diag a
  have eq := w.endAt ir a (show D x x-1+1=D x x by omega)
  have b := w.exactRow l yn (show D x x-1<D x x by omega) (by omega)
  have := v.bound_le l yn
  omega

theorem Tight.readAt (w : Tight r n i D M B) (ir : i<r) (v : Valid D n)
    (l : x≤y) (yn : y<n) (h : M x y=x+1) :
    ∃ t, t<D y y ∧ B y t=x := by
  have a := l.trans_lt yn
  have b := w.contains ir v l yn h
  have := v.diag a
  have lt : D x x-1<D x y := by omega
  exact ⟨_,lt.trans_le (targets v l yn),(w.same l yn lt).symm.trans
    (w.endAt ir a (by omega))⟩

theorem old_lt_lift {x d : ℕ} (h : old c u x<liftPrice c u d) : x<d := by
  unfold old liftPrice at h;split_ifs at h <;> omega

theorem Tight.old (w : Tight r n i D M B) (ir : i<r) (hk : k≤r)
    (v : Valid D n) (a : c<u) (hu : u<n) (ok : Allowed D c u k j i)
    (xy : x≤y) (hy : y<n) (ht : t<updated D c u k i x x)
    (gt : extend D 0 c u k i B x t < liftPrice c u (M x y)) :
    t<updated D c u k i x y := by
  have hx := xy.trans_lt hy
  by_cases b : branch D c k i x
  · have hl := line b hx v
    have c0 := a.trans hu
    have h0 := v.diag c0
    have q := v.strict a hu
    rw [ok.1 b.1] at q
    rw [updated,if_pos ⟨b,hl⟩] at ht
    by_cases l : t+1<D c c
    · have eq := w.unchanged v a hu ok hx (by omega : t<D x x) l
      simp only [Nat.zero_add] at eq
      rw [eq] at gt
      exact (w.exactRow xy hy (by omega : t<D x x) (old_lt_lift gt)).trans_le updated_ge
    have lt : D c c-1<D c c := by omega
    have atx : B x (D c c-1)=c :=
      (w.same b.2.1 hx (lt.trans_le b.2.2)).symm.trans (w.endAt ir c0 (by omega))
    have atu : B u (D c c-1)=c := (w.below a hu ok hx b lt).symm.trans atx
    rw [changed b,Nat.zero_add,Nat.zero_add] at gt
    have cover : c < M x y := by
      by_contra! small
      rw [liftPrice,if_pos small] at gt
      split at gt
      · next d =>
        have e := (show D c c-1 ≤ t by omega).eq_or_lt.elim
          (fun k => (congrArg (B u) k).le) (fun k => (w.up hu k d).le)
        omega
      next d =>
        have l := w.late v hk hx b
          (show D c c≤t-(D u u-D c c) by omega) (by omega)
        unfold Price.old at gt;split at gt <;> omega
    have high := w.exactRow xy hy (lt.trans_le hl) (atx.trans_lt cover)
    rw [updated,if_pos ⟨b,by omega⟩]
    split at gt
    · omega
    have m := w.exactRow xy hy (by omega : t-(D u u-D c c)<D x x) (old_lt_lift gt)
    omega
  rw [plain b,Nat.zero_add,Nat.zero_add] at gt
  rw [updated,if_neg (fun q => b q.1)] at ht
  exact (w.exactRow xy hy ht (old_lt_lift gt)).trans_le updated_ge

#print axioms Tight.old
end OneY.PairPTO.Window.Stamp
