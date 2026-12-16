import YNext.Prior

/-! Persistence of the endpoint types under a raw copy. This closes
the geometric invariant used on both sides of the comparison. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

namespace Cut
local notation "C" => active X
local notation "P" => Line.pivot (active X)
local notation "L" => Line.minPt (active X)
local notation "N" => X.length
local notation "K" => dim (active X)
local notation "W" => IBLP.copy X
local notation "σ" => shiftPt X
variable (a : Cut X)
include a

theorem ports_next (g : Site W i) (p : 0<t) (q : t<dim (line W i)) :
    dim (line W ((line W i).dst t))=t ∧ OpenTop (line W ((line W i).dst t)) := by
  rcases a.old_or_new g with ⟨l,b⟩|⟨m,l,b,rfl⟩
  · rw [a.kept l.1 b] at q ⊢
    have s := a.row l
    rw [a.kept (s.atPos p q.le).1 ((s.tail q).trans b)]
    exact a.ports l p q
  have r := a.row (a.live l b)
  rw [dim_map (a.face l b)] at q
  rw [dst_map (a.face l b) r.sh q.le]
  have v := a.ports (a.live l b) p q
  by_cases u : P≤(line X m).dst t
  · have e := a.face u ((r.tail q).le.trans b)
    rw [OpenTop,dim_map e,e.per]
    exact v
  rcases Nat.eq_zero_or_pos K with z|pos
  · have e := Nat.lt_of_not_ge u
    rw [a.past (by rw [(a.top.flat z).1];exact e),a.kept (r.atPos p q.le).1 ((r.tail q).trans_le b)]
    exact v
  obtain ⟨k,w⟩ := a.crossed_positive l b pos p q (Nat.lt_of_not_ge u)
  rw [w,a.maps k.le,a.kept (a.top.atPos p k.le).1 (a.top.tail k)]
  exact a.dist p k

theorem cuts_next (g : Site W i) (p : 0<dim (line W i)) :
    Matches (line W i) (line W (line W i).pivot) ∧
    (dim (line W (line W i).pivot)=dim (line W i) → OpenTop (line W (line W i).pivot)) := by
  rcases a.old_or_new g with ⟨l,b⟩|⟨m,l,b,rfl⟩
  · rw [a.kept l.1 b] at p ⊢
    have s := a.row l
    rw [a.kept (s.pin p).1 (s.sh.pivotLt.trans b)]
    exact a.cuts l p
  have r := a.row (a.live l b)
  have z := a.face l b
  rw [dim_map z] at p
  rw [Matches,z.pivot r.sh,dim_map z]
  have v := a.cuts (a.live l b) p
  by_cases u : P≤(line X m).pivot
  · have e := a.face u (r.sh.pivotLt.le.trans b)
    rw [OpenTop,dim_map e,e.per]
    exact v
  by_cases f : (line X m).pivot<L
  · rw [a.past f,a.kept (r.pin p).1 (r.sh.pivotLt.trans_le b)]
    exact v
  obtain ⟨k,_,w⟩ := a.source_position l b p (Nat.le_of_not_gt f) (Nat.lt_of_not_ge u)
  rw [w,a.maps k.le,a.kept (a.top.atPos p k.le).1 (a.top.tail k)]
  exact ⟨.inr (.inr (a.dist p k).1),fun _ => (a.dist p k).2⟩

theorem seam_low (p : 0<(line W N).father) (h : 2≤dim (line W (line W N).father))
    (d : dim (line X P) ≤ 1) :
    OpenTop (line W (line W N).father) := by
  rcases Nat.eq_zero_or_pos K with z|pos
  · rw [a.moved_parent z] at h p ⊢
    rw [a.kept p ((a.row (a.live le_rfl a.room.le)).sh.left.trans a.room)] at h ⊢
    exact a.low (a.live le_rfl a.room.le) d p h
  rw [a.top_parent pos] at p h ⊢
  rw [a.kept p a.ctrl.left] at h ⊢
  rcases Nat.eq_or_lt_of_le pos with e|t
  · exact a.lastLow e.ge p h
  rw [←a.top.backFather pos]
  exact (a.dist (by omega : 0<K-1) (by omega)).2

theorem low_next (g : Site W i) (d : dim (line W i) ≤ 1) (p : 0<(line W i).father)
    (h : 2≤dim (line W (line W i).father)) : OpenTop (line W (line W i).father) := by
  rcases a.old_or_new g with ⟨l,b⟩|⟨m,l,b,rfl⟩
  · rw [a.kept l.1 b] at p d h ⊢
    have s := a.row l
    rw [a.kept p (s.sh.left.trans b)] at h ⊢
    exact a.low l d p h
  rw [dim_map (a.face l b)] at d
  rcases l.eq_or_lt with rfl|t
  · rw [a.topAt] at p h ⊢
    exact a.seam_low p h d
  have r := a.row (a.live l b)
  have e : Qedge X (line X m).father m := ⟨r.sh.left,b,rfl⟩
  have q := ((a.allUnder l b).pop e t).le
  have f := a.face q (r.sh.left.le.trans b)
  rw [a.pushed l b,dim_map f] at h
  rw [a.pushed l b,OpenTop,dim_map f,f.per]
  exact a.low (a.live l b) d (a.pos.trans_le q) h

theorem preserve : Audit W := by
  refine ⟨a.ordered,?_,fun g p q => a.ports_next g p q,fun g p => a.cuts_next g p,
    fun g p h q => a.wall_next g p h q,fun g h d v => a.prior_next g h d v,
    fun g d p h => a.low_next g d p h,fun g p h q w => a.visits g p h q w⟩
  intro i g
  rcases a.old_or_new g with ⟨l,b⟩|⟨m,l,b,rfl⟩
  · exact a.kept_row l b
  exact a.straight l b

theorem more : Cut W := ⟨a.preserve,a.toFrame.next⟩

theorem iter (m : ℕ) : Cut (copies X m) := by
  induction m with
  | zero => exact a
  | succ m ih => exact ih.more

#print axioms preserve
#print axioms iter
end Cut
end YNext
