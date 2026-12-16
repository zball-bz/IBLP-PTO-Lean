import Carry.Raise

/-! The crossing formula. At a lower level the old cut reads exactly
the roots of the old destination. At the paying level only the strict
initial part of this list needs to agree. -/
namespace OneY.PairPTO.Window.Stamp
open Score
open Price (old old_cut old_of_lt old_of_ge old_strict liftPrice)
variable {r H n c u k j i x y t l p b : ℕ} {D : Score} {M : Price} {B : ℕ → ℕ → ℕ}

theorem targets (v : Valid D n) (xy : x≤y) (hy : y<n) : D x y≤D y y :=
  xy.eq_or_lt.elim (fun e => by rw [e]) (fun e => (v.strict e hy).le)

theorem Chart.old_read (C : Chart r H n i D M B) (v : Valid D n)
    (hk : k≤r) (a : c<u) (hu : u<n) (ok : Allowed D c u k j i)
    (xy : x≤y) (hy : y<n) (ht : t<updated D c u k i x y) :
    extend D H c u k i B x t = extend D H c u k i B y t ∧
      extend D H c u k i B x t < liftPrice (H+c) (H+u) (Visible H M x y) := by
  obtain ⟨e,q,z,l⟩ := C.read v hk a hu ok xy hy ht
  have b := C.pays xy hy z
  have m := Price.liftPrice_mono (c:=H+c) (u:=H+u) b
  rw [Price.liftPrice_succ] at m
  exact ⟨e,lt_of_le_of_lt l m⟩

theorem Chart.relay (C : Chart r H n i D M B) (v : Valid D n)
    (a : c<u) (hu : u<n) (ok : Allowed D c u k j i)
    (pay : i=k → B c j=p)
    (ht : t<Score.cap D u k j i) (reserve : t+1<D u u) :
    extend D H c u k i B c t = B u t ∧ B u t < Prices.cap k p (H+u) i := by
  by_cases l : i<k
  · have bc : branch D c k i c := ⟨l,le_rfl,le_rfl⟩
    have lim : t<D u u := by omega
    rw [changed bc,if_pos lim,Prices.cap,if_pos l]
    have eq := ok.1 l
    have z := v.strict a hu
    rw [eq] at z
    have lift : B u t < H+u := by
      exact (C.up hu (Nat.lt_succ_self t) (by omega)).trans_le (C.room hu (by omega))
    exact ⟨rfl,lift⟩
  have e : i=k := by unfold Score.cap at ht;split_ifs at ht <;> omega
  have lt : t<j := by simpa [Score.cap,l,e] using ht
  have less := (ok.2 e).trans (v.bound a hu)
  have sub := C.up (a.trans hu) lt less
  have sm := sub.trans_le (C.room (a.trans hu) less)
  have eq := C.same a.le hu (lt.trans (ok.2 e))
  have nb : ¬branch D c k i c := fun w => l w.1
  rw [plain nb,old_of_lt sm,Prices.cap,if_neg l,if_pos e,←eq,←pay e]
  exact ⟨rfl,sub⟩

theorem Chart.cross (C : Chart r H n i D M B) (v : Valid D n)
    (hk : k≤r) (a : c<u) (hu : u<n) (ok : Allowed D c u k j i)
    (pay : i=k → B c j=p) (_cx : c≤x) (xu : x<u) (cy : c≤y) (hy : y<n)
    (ht : t < Score.seam D c u k j i x y) :
    B x t = extend D H c u k i B y t ∧
    B x t < Price.seam M (H+c) (H+u) (Prices.cap k p (H+u) i) (H+x) (H+y) := by
  unfold Score.seam at ht
  obtain ⟨⟨lo,base⟩,right⟩ := lt_min_iff.mp ht |>.imp_left lt_min_iff.mp
  have lim : t+1<D u u := Nat.lt_of_le_of_lt base (v.strict xu hu)
  obtain ⟨a1,a2⟩ := C.relay v a hu ok pay lo lim
  obtain ⟨b1,b2⟩ := C.old_read v hk a hu ok cy hy right
  have e := C.same xu.le hu base
  have f := C.pays xu.le hu base
  rw [e,←a1] at f ⊢
  exact ⟨b1,lt_min (lt_min (a1.trans_lt a2) f) b2⟩

theorem Chart.copy_edge (C : Chart r H n i D M B) (v : Valid D n)
    (w : Price.Valid M (H+n)) (hk : k≤r) (a : c<u) (hu : u<n)
    (ok : Allowed D c u k j i) (pay : i=k → B c j=p)
    (xy : x≤y) (hy : y<n+(u-c))
    (ht : t < Score.copy D c u k j i x y) :
    put D H c u k i B x t = put D H c u k i B y t ∧
    put D H c u k i B x t <
      Visible H (Price.copy M (H+c) (H+u) (Prices.cap k p (H+u) i)) x y := by
  by_cases e : y<u
  · rw [copy_internal e] at ht
    rw [put,put,if_pos (xy.trans_lt e),if_pos e,Visible,
        Price.copy_internal (by omega : H+y<H+u)]
    exact ⟨C.same xy (by omega) ht,C.pays xy (by omega) ht⟩
  have get (x : ℕ) (h : u≤x) : old c u (x-(u-c))=x := by
    rw [old_of_ge (by omega : c≤x-(u-c))];omega
  let Y := y-(u-c)
  have cy : c≤Y := by unfold Y;omega
  have yn : Y<n := by unfold Y;omega
  have oy : old c u Y=y := get _ (by omega)
  rw [←oy] at ht
  rw [←oy,Visible,←old_offset]
  by_cases d : x<c ∨ u≤x
  · let X := if x<c then x else x-(u-c)
    have ox : old c u X=x := by unfold X old;split_ifs <;> omega
    have le : X≤Y := by unfold X Y;split_ifs <;> omega
    rw [←ox,copy_old a le] at ht
    have z := v.updated (c:=c) (u:=u) (k:=k) (i:=i)
    rw [←ox,C.put_at_old a hu (ht.trans_le (z.bound_le le yn)),
       C.put_at_old a hu (ht.trans_le (targets z le yn)),←old_offset,
       w.copy_old (by omega : H+c<H+u) (by omega : H+X≤H+Y) (by omega : H+Y<H+n)]
    exact C.old_read v hk a hu ok le yn ht
  have xu : x<u := by omega
  have cx : c≤x := by omega
  rw [copy_cross a cx xu cy] at ht
  have rhs : t < updated D c u k i c Y := (lt_min_iff.mp ht).2
  have middle := rhs.trans_le (targets v.updated cy yn)
  have om : H+u≤old (H+c) (H+u) (H+Y) := by rw [old_of_ge (by omega : H+c≤H+Y)];omega
  rw [C.put_at_old a hu middle,put,if_pos xu,Price.copy,
    if_neg (by omega : ¬old (H+c) (H+u) (H+Y)<H+u),if_neg (by omega : ¬H+x<H+c),
    if_pos (by omega : H+x<H+u),old_of_ge (by omega : H+c ≤ H+Y),Nat.add_sub_cancel]
  exact C.cross v hk a hu ok pay cx xu cy yn ht

#print axioms Chart.copy_edge
end OneY.PairPTO.Window.Stamp
