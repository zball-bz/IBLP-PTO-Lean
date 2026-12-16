import Carry.Stamp

/-! Shared readings and strict order after one vertical increase.
The extra row interval at a moved column is read directly from u. -/
namespace OneY.PairPTO.Window.Stamp
open Score
open Price (old old_cut old_of_lt old_of_ge old_strict)
variable {r H n c u k j i x y t l : ℕ} {D : Score} {M : Price} {B : ℕ → ℕ → ℕ}

theorem line (b : branch D c k i x) (hx : x<n) (v : Valid D n) :
    D c c ≤ D x x := b.2.2.trans ((b.2.1.eq_or_lt).elim
      (fun e => by rw [e]) (fun l => (v.strict l hx).le))

theorem plain (h : ¬branch D c k i x) :
    extend D H c u k i B x t=old (H+c) (H+u) (B x t) := by
  simp [extend,h]

theorem changed (b : branch D c k i x) :
    extend D H c u k i B x t =
      if t<D u u then B u t else old (H+c) (H+u) (B x (t-(D u u-D c c))) := by
  simp [extend,b]

theorem Chart.rise (C : Chart r H n i D M B) (v : Valid D n)
    (hk : k≤r) (a : c<u) (hu : u<n) (ok : Allowed D c u k j i)
    (hx : x<n) (lt : l<t) (ht : t<updated D c u k i x x) :
    extend D H c u k i B x l < extend D H c u k i B x t := by
  by_cases b : branch D c k i x
  · rw [changed b,changed b]
    have q := v.strict a hu
    rw [ok.1 b.1] at q
    rw [updated,if_pos ⟨b,line b hx v⟩] at ht
    split_ifs with ll tt tt
    · exact C.up hu lt tt
    · have h := C.late v hk hx b (by omega : D c c≤t-(D u u-D c c)) (by omega)
      rw [old_of_ge h.le]
      exact (C.room hu ll).trans_lt (by omega)
    · omega
    exact old_strict (C.up hx (by omega) (by omega))
  rw [plain b,plain b]
  rw [updated,if_neg (fun h => b h.1)] at ht
  exact old_strict (C.up hx lt ht)

theorem Chart.endRow (C : Chart r H n i D M B) (v : Valid D n)
    (a : c<u) (hu : u<n) (ok : Allowed D c u k j i) (ir : i<r)
    (hx : x<n) (ht : t+1=updated D c u k i x x) :
    extend D H c u k i B x t = H+old c u x := by
  by_cases b : branch D c k i x
  · have q := v.strict a hu
    rw [ok.1 b.1] at q
    rw [updated,if_pos ⟨b,line b hx v⟩] at ht
    rw [changed b]
    rcases b.2.1.eq_or_lt with e|l
    · subst x
      rw [if_pos (by omega : t<D u u),C.diag ir hu (show t+1=D u u by omega),old_cut a]
    have gt := b.2.2.trans_lt (v.strict l hx)
    rw [if_neg (by omega : ¬t<D u u),C.diag ir hx (by omega :
      t-(D u u-D c c)+1=D x x),old_offset]
  rw [updated,if_neg (fun h => b h.1)] at ht
  rw [plain b,C.diag ir hx ht,old_offset]

theorem Chart.fixed (C : Chart r H n i D M B)
    (hk : k≤r) (ir : i=r) (hx : x<n) (ht : t<updated D c u k i x x) :
    extend D H c u k i B x t < H := by
  have b : ¬branch D c k i x := fun h => by have := h.1;omega
  rw [updated_above (by omega : k≤ i)] at ht
  have lt := C.pub ir hx ht
  rw [plain b,old_of_lt (by omega : B x t<H+c)]
  exact lt

theorem Chart.unchanged (C : Chart r H n i D M B) (v : Valid D n)
    (a : c<u) (hu : u<n) (ok : Allowed D c u k j i)
    (hx : x<n) (_ht : t<D x x) (low : t+1<D c c) :
    extend D H c u k i B x t = old (H+c) (H+u) (B x t) := by
  by_cases b : branch D c k i x
  · have q := v.strict a hu
    rw [ok.1 b.1] at q
    have small : t<D c c := by omega
    have eq := C.same b.2.1 hx (small.trans_le b.2.2)
    have sub := a.trans hu
    have less : B x t<H+c := by
      rw [←eq]
      exact (C.up sub (Nat.lt_succ_self t) low).trans_le (C.room sub low)
    rw [old_of_lt less,changed b,if_pos (by omega : t<D u u),C.below a hu ok hx b small]
  exact plain b

/-- One old row accounts for a new shared row. Its new reading may
be smaller than the transported old one, which is precisely the
weakening permitted by the mixed diagram. -/
theorem Chart.read (C : Chart r H n i D M B) (v : Valid D n)
    (hk : k≤r) (a : c<u) (hu : u<n) (ok : Allowed D c u k j i)
    (xy : x≤y) (hy : y<n) (ht : t<updated D c u k i x y) :
    extend D H c u k i B x t = extend D H c u k i B y t ∧
    ∃ q, q<D x y ∧ extend D H c u k i B x t≤old (H+c) (H+u) (B x q) := by
  have hx := xy.trans_lt hy
  by_cases w : D c c ≤ D x y
  · have iff := v.branch_iff (c:=c) (k:=k) (i:=i) xy hy w
    by_cases b : branch D c k i x
    · have d := iff.mp b
      have fc := b.2.1.trans_lt hx
      have pos := v.diag fc
      have q := v.strict a hu
      rw [ok.1 b.1] at q
      rw [updated,if_pos ⟨b,w⟩] at ht
      rw [changed b,changed d]
      split
      · next l =>
        have low : D c c-1<D c c := by omega
        have same := C.same b.2.1 hx (low.trans_le b.2.2)
        rw [C.diag (b.1.trans_le hk) fc (show D c c-1+1=D c c by omega)] at same
        refine ⟨rfl,D c c-1,by omega,?_⟩
        rw [←same,old_cut (by omega : H+c<H+u)]
        exact C.room hu l
      · have s : t-(D u u-D c c)<D x y := by omega
        rw [C.same xy hy s]
        exact ⟨rfl,_,s,by rw [C.same xy hy s]⟩
    have d := mt iff.mpr b
    rw [updated,if_neg (fun u => b u.1)] at ht
    rw [plain b,plain d,C.same xy hy ht]
    exact ⟨rfl,t,ht,by rw [C.same xy hy ht]⟩
  rw [updated,if_neg (fun u => w u.2)] at ht
  have ly : D x y ≤ D y y := xy.eq_or_lt.elim (fun e => by rw [e])
    (fun e => (v.strict e hy).le)
  have z : t+1<D c c := by omega
  rw [C.unchanged v a hu ok hx (ht.trans_le (v.bound_le xy hy)) z,
      C.unchanged v a hu ok hy (ht.trans_le ly) z,C.same xy hy ht]
  exact ⟨rfl,t,ht,by rw [C.same xy hy ht]⟩

#print axioms Chart.read
end OneY.PairPTO.Window.Stamp
