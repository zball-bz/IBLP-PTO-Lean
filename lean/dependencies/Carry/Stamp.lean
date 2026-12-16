import Carry.Gap

/-!
Reading geometric rows as moving roots. A column does not have to
use every earlier position. On a shared row the two readings agree.
-/
namespace OneY.PairPTO.Window.Stamp
open Score
open Price (old old_cut old_of_lt old_of_ge old_strict)
variable {r H n c u k j i x y t l : ℕ} {D : Score} {M : Price} {B : ℕ → ℕ → ℕ}

def Visible (H : ℕ) (M : Price) (x y : ℕ) := M (H+x) (H+y)

structure Chart (r H n i : ℕ) (D : Score) (M : Price) (B : ℕ → ℕ → ℕ) : Prop where
  room : ∀ {x t}, x<n → t<D x x → B x t ≤ H+x
  up : ∀ {x l t}, x<n → l<t → t<D x x → B x l < B x t
  diag : i<r → ∀ {x t}, x<n → t+1=D x x → B x t=H+x
  pub : i=r → ∀ {x t}, x<n → t<D x x → B x t<H
  same : ∀ {x y t}, x≤y → y<n → t<D x y → B x t=B y t
  pays : ∀ {x y t}, x≤y → y<n → t<D x y → B x t < Visible H M x y

def extend (D : Score) (H c u k i : ℕ) (B : ℕ → ℕ → ℕ) (x q : ℕ) :=
  if branch D c k i x ∧ q<D u u then B u q
  else old (H+c) (H+u) (B x (if branch D c k i x then q-(D u u-D c c) else q))

def put (D : Score) (H c u k i : ℕ) (B : ℕ → ℕ → ℕ) (x q : ℕ) :=
  if x<u then B x q else extend D H c u k i B (x-(u-c)) q

theorem old_offset (H c u x : ℕ) :
    old (H+c) (H+u) (H+x) = H+old c u x := by
  unfold old;split_ifs <;> omega

theorem Chart.earlier (C : Chart r H n i D M B) (h : x<c) (l : c<u) (hu : u<n)
    (tq : t<D x x) :
    extend D H c u k i B x t=B x t := by
  have a : ¬branch D c k i x := fun p => h.not_ge p.2.1
  have m := C.room (h.trans (l.trans hu)) tq
  simp only [extend, a, false_and, ↓reduceIte,old_of_lt (by omega : B x t < H+c)]

theorem Chart.put_at_old (C : Chart r H n i D M B) (a : c<u) (hu : u<n)
    (ht : t < updated D c u k i x x) :
    put D H c u k i B (old c u x) t=extend D H c u k i B x t := by
  by_cases h : x<c
  · rw [updated_frozen h] at ht
    rw [old_of_lt h,put,if_pos (h.trans a),C.earlier h a hu ht]
  rw [old_of_ge (by omega : c≤x),put,if_neg (by omega : ¬x+(u-c)<u),Nat.add_sub_cancel]

theorem linked (b : branch D c k i x) : D c c ≤ D c x := b.2.2

theorem Chart.below (C : Chart r H n i D M B) (hc : c<u) (hu : u<n)
    (ok : Allowed D c u k j i) (hx : x<n)
    (b : branch D c k i x) (small : t < D c c) :
    B x t=B u t := by
  rw [←C.same b.2.1 hx (small.trans_le b.2.2),C.same hc.le hu
    (show t<D c u by rw [ok.1 b.1];exact small)]

theorem Chart.late (C : Chart r H n i D M B) (v : Valid D n)
    (hk : k≤r) (hx : x<n) (b : branch D c k i x)
    (l : D c c≤t) (u : t < D x x) : H+c < B x t := by
  have cn := b.2.1.trans_lt hx
  have p := v.diag cn
  have low : D c c-1 < D c c := by omega
  have e := C.same b.2.1 hx (low.trans_le b.2.2)
  rw [C.diag (b.1.trans_le hk) cn (show D c c-1+1=D c c by omega)] at e
  exact e.trans_lt (C.up hx (by omega : D c c-1<t) u)

theorem Chart.house (C : Chart r H n i D M B) (v : Valid D n)
    (a : c<u) (hu : u<n) (hx : x<n)
    (tq : t<updated D c u k i x x) :
    extend D H c u k i B x t ≤ H+old c u x := by
  unfold extend
  split
  · next w =>
    have b := w.1.2.1
    rw [old_of_ge b]
    exact (C.room hu w.2).trans (by omega)
  · split
    · next m b =>
      have bound : t-(D u u-D c c)<D x x := by
        have := v.diag hx
        unfold updated at tq;split at tq <;> omega
      rw [←old_offset]
      have g := C.room hx bound
      exact g.eq_or_lt.elim (fun z => (congrArg (old (H+c) (H+u)) z).le) (fun z => (old_strict z).le)
    · next nb =>
      simp only [updated,nb,false_and,↓reduceIte] at tq
      rw [←old_offset]
      have g := C.room hx tq
      exact g.eq_or_lt.elim (fun z => (congrArg (old (H+c) (H+u)) z).le) (fun z => (old_strict z).le)

end OneY.PairPTO.Window.Stamp
