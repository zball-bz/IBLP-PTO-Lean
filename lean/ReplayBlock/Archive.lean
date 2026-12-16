import ReplayBlock.Complete

/-! The final page of a saved position is cut at its last reserved
cell. This fixes the final stop, but leaves the ambient diagram and
every earlier mark unchanged. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {m n v i j x : ℕ} {B E : Book} {D : Layout m} {p q w : Position m} {a : Mark m} {c : Fn}

theorem Rack.move (r : Rack m B v c n) (d : Front B E v (top m (c n))) :
    Rack m E v c n :=
  ⟨r.first.move (d.low (top_mono (r.le (Nat.zero_le _) le_rfl))),
    fun _ e => (r.step _ e).move (d.low (top_mono (r.le e le_rfl)))⟩

theorem Routing.rack (h : Routing D B v) (r : Rack m B v c n)
    (b : top m (c n)≤(B v).stop) :
    Rack m (D.dest B) (D.level v) (D.cols B v ∘ c) n := by
  have t {i j} (d : Across m B m v i j) (l : top m j≤(B v).stop) :
      Across m (D.dest B) m (D.level v) (D.cols B v i) (D.cols B v j) :=
    fun _ e => Edge.jump (h.edges (d _ e) le_rfl ((cell_mono le_rfl e).trans l))
  refine ⟨?_,fun _ e => t (r.step _ e) ((top_mono (r.le e le_rfl)).trans b)⟩
  have c' := t r.first ((top_mono (r.le (Nat.zero_le _) le_rfl)).trans b)
  rw [(D.cols B v).zero] at c'
  exact c'

namespace Position
variable (p : Position m)

def archive := p.B.limit p.u (top m (p.c p.n))

theorem take : Front p.B p.archive p.u (top m (p.c p.n)) := Front.taken ..

theorem length : (p.archive p.u).stop=top m (p.c p.n) := by
  rw [archive,Book.at_end];rfl

theorem saved : p.loc=key m p.archive p.u (p.c 0) :=
  (p.take.low (p.room (Nat.zero_le _))).stamp

theorem saved_first : (p.archive p.u).atN (cell m (p.c 0) 0)=p.first :=
  (p.take.addr _ p.start).symm

theorem saved_last : (p.archive p.u).atN (p.archive p.u).stop=p.last := by
  rw [p.length,←p.take.addr _ le_rfl]

theorem seen : Seen p.archive p.u p.loc :=
  ⟨p.saved,le_rfl,(p.room (Nat.zero_le _)).trans_eq p.length.symm⟩

theorem oldPath {X : Diagram} (s : Path IBLP.D X) (h : SameRows p.X X p.last) :
    Trail m p.archive X p.u (p.archive p.u).stop := by
  rw [p.length]
  exact p.path.move p.take p.path.long le_rfl h s

end Position

namespace Mounted
variable (h : Mounted D p.archive p.u)
include h

def replica (h : Mounted D p.archive p.u) : Position m where
  X := out D.block
  B := D.dest p.archive
  u := D.level p.u
  c := D.cols p.archive p.u ∘ p.c
  n := p.n
  rack := h.chart.toRouting.rack (p.rack.move p.take) p.length.ge
  path := by
    have q := h.chart.path
    rw [h.stop _ le_rfl,p.length,span_top] at q
    exact q

theorem image : D.image p.loc=h.replica.loc := h.chart.toRouting.image p.seen

theorem address (l : i≤top m (p.c p.n)) :
    (D.dest p.archive (D.level p.u)).atN (span m (D.cols p.archive p.u) i)=
      D.block.φ ((p.B p.u).atN i) := by
  rw [h.chart.atN le_rfl _ (l.trans_eq p.length.symm) (fun e => (e.not_ge h.active).elim),
    ←p.take.addr _ l]

theorem entry : h.replica.first=D.block.φ p.first := by
  have q := h.address p.start
  rw [span_cell _ _ _ (Nat.zero_le _)] at q
  exact q

theorem exit : h.replica.last=D.block.φ p.last := by
  have q := h.address le_rfl
  rw [span_top] at q
  exact q

theorem high : D.block.P ≤ p.last := by
  rw [←p.saved_last,h.seam.src.cut]
  exact h.path.belowOld h.active (by
    rcases h.active.eq_or_lt with e|e
    · rw [endAt,if_pos e,←e];exact h.seam.src.covered
    rw [endAt,if_neg e.ne];exact h.seam.src.covered)

#print axioms replica
#print axioms high
end Mounted
end GapStudy.Station
