import YNext.Columns

/-! One-step preservation of the *physical* column order. A leading
part of the first copied column reuses the old last column verbatim. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

open OneY.PairPTO (Price)
open OneY.PairPTO.Price (old old_of_lt old_of_ge old_cut old_strict)
namespace Chart
variable {Q V : ℕ → ℕ → Option ℕ} {f g : ℕ → ℕ → ℕ} {H : ℕ}

namespace Work
variable (a : Work X x c k H f Q)
include a
local notation "C" => active X
local notation "P" => Line.pivot (active X)
local notation "L" => Line.minPt (active X)
local notation "N" => X.length
local notation "K" => dim (active X)
local notation "W" => IBLP.copy X
local notation "σ" => shiftPt X
local notation "dlt" => (x-c)
local notation "fwd" => push X x c f

theorem cx : c<x := (a.edge le_rfl a.slot (fun _ => le_rfl) a.which).1

theorem top : Stamp X f c x k := (a.edge le_rfl a.slot (fun _ => le_rfl) a.which).2

theorem row_count : K=k+1 := by rw [←activeLine,←a.endAt];exact a.top.dim

theorem from_col (l : t≤k+1) : (C).atN t=f c t := by
  rw [←activeLine,←a.endAt];exact a.top.left _ l

theorem to_col (l : t≤k+1) : (C).dst t=f x t := by
  rw [←activeLine,←a.endAt];exact a.top.right _ l

theorem start : L=f c 0 := a.from_col (Nat.zero_le _)

theorem pivot : P=f c (k+1) := by
  change (C).atN K=_
  rw [a.row_count,a.from_col le_rfl]

theorem covers (l : t≤k+1) : σ (f c t) = f x t := by
  rw [←a.from_col l,a.cut.maps (by rw [a.row_count];exact l),a.to_col l]

theorem prior (h : j< c) (l : t≤H) : f j t<L := by
  rw [a.start]
  exact a.grid.sep h (Nat.lt_succ_of_lt a.cx) l

theorem past_col (h : c<j) (l : j≤x) (q : t≤H) : P<f j t := by
  rw [a.pivot]
  exact a.grid.ord h (Nat.lt_succ_of_le l) a.slot q

theorem post (lo : c≤j) (hi : j≤x) (e : j=c → k≤t) (u : t<H) :
    P ≤ f j (t+1) := by
  rcases lo.eq_or_lt with rfl|p
  · rw [a.pivot]
    exact a.grid.le (Nat.lt_succ_of_lt a.cx) (Nat.succ_le_succ (e rfl)) u
  exact (a.past_col p hi u).le

theorem active_line (l : j≤x) (u : t<H) (v : j=x → t≤k) : f j (t+1) ≤ N := by
  rw [←a.endAt]
  rcases l.eq_or_lt with rfl|h
  · exact a.grid.le (Nat.lt_succ_self _) (Nat.succ_le_succ (v rfl)) a.slot
  exact (a.grid.ord h (Nat.lt_succ_self _) u a.slot).le

theorem can (l : j≤x) (q : t≤H) : CanSend C (f j t) := by
  intro g b
  rcases lt_trichotomy j c with h|rfl|h
  · exact (g.not_gt (a.prior h q)).elim
  · have d : t<k+1 := by
      by_contra! r
      have u := a.grid.le (Nat.lt_succ_of_le l) r q
      rw [←a.pivot] at u
      exact b.not_ge u
    have u := a.cut.top.left (t:=t) (by rw [a.cut.top.count,a.row_count];omega)
    rw [a.from_col d.le] at u
    exact a.cut.domain u g b
  exact (b.not_ge (a.past_col h l q).le).elim

omit a in
theorem kept (_a : Work X x c k H f Q) (h : j<x) : fwd j t=f j t := if_pos h

theorem shifted (l : c≤j) : fwd (j+dlt) t=σ (f j t) := by
  have := a.cx
  rw [push,if_neg (by omega),Nat.add_sub_cancel]

theorem moved (_l : j≤x) (q : t≤H) : fwd (old c x j) t=σ (f j t) := by
  rcases lt_or_ge j c with h|h
  · rw [old_of_lt h,a.kept (h.trans a.cx),a.cut.past (a.prior h q)]
  rw [old_of_ge h,a.shifted h]

theorem seam (l : t ≤ k+1) : fwd x t=f x t := by
  have b := a.moved a.cx.le (l.trans a.slot)
  rw [old_cut a.cx,a.covers l] at b
  exact b

theorem split_col (h : j≤x+dlt) (p : x≤j) : ∃ i, c≤ i ∧ i≤x ∧ j=i+dlt := by
  have := a.cx
  exact ⟨j-dlt,by omega,by omega,by omega⟩

theorem shape : Grid (x+dlt+1) H fwd := by
  have diff := a.cx
  constructor
  · intro j t u b l h
    by_cases v : j<x
    · rw [a.kept v,a.kept v]
      exact a.grid.climb (Nat.lt_succ_of_lt v) l h
    obtain ⟨y,m,o,rfl⟩ := a.split_col (Nat.le_of_lt_succ b) (Nat.le_of_not_gt v)
    rw [a.shifted m,a.shifted m]
    exact a.cut.order (a.can o (l.le.trans h)) (a.can o h)
      (a.grid.climb (Nat.lt_succ_of_le o) l h)
  intro i j t l h d
  by_cases v : j<x
  · rw [a.kept (l.trans v),a.kept v]
    exact a.grid.sep l (Nat.lt_succ_of_lt v) d
  obtain ⟨y,m,o,rfl⟩ := a.split_col (Nat.le_of_lt_succ h) (Nat.le_of_not_gt v)
  rw [a.shifted m]
  by_cases q : i<x
  · rw [a.kept q]
    have u : f i t < f x 0 := a.grid.sep q (Nat.lt_succ_self _) d
    rcases m.eq_or_lt with rfl|z
    · rw [a.covers (Nat.zero_le _)];exact u
    have w := a.grid.sep z (Nat.lt_succ_of_le o) (Nat.zero_le H)
    have gt := a.cut.order (a.can a.cx.le (Nat.zero_le H)) (a.can o (Nat.zero_le H)) w
    rw [a.covers (Nat.zero_le _)] at gt
    exact u.trans gt
  obtain ⟨z,b,w,rfl⟩ := a.split_col (by omega) (by omega : x≤ i)
  rw [a.shifted b]
  exact a.cut.order (a.can w d) (a.can o (Nat.zero_le H))
    (a.grid.sep (by omega : z<y) (Nat.lt_succ_of_le o) d)

theorem top_next : fwd (x+dlt) (k+1)=(W).length := by
  rw [a.shifted a.cx.le,a.endAt,a.cut.strip a.cut.room.le,a.cut.length]

#print axioms Work.top_next
#print axioms Work.shape
end Work
end Chart
end YNext
