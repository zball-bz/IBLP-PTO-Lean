import Station.Adjoin

/-! Obtain the new segment by descending through the auxiliary
column and completing the third row. The single ordinary slot case
is included. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
variable {m i j n x y l u v z : ℕ} {B E : Book} {X Y : Diagram} {f : Fn}

theorem skip_last (e : i<j) (m : ℕ) : peak m i<turn m j :=
  (early e).trans_le (Nat.le_add_right ..)

structure NewSegment (m : ℕ) (B : Book) (X : Diagram) (v i : ℕ) (E : Book) (Y : Diagram) : Prop where
  move : IBLP.Shift.R Y < IBLP.Shift.R X
  path : Trail m E Y (v+1) (top m i)
  previous : Front B E v (peak m i)
  station : Rise m E v i
  before : SameRows X Y ((B v).atN (peak m i))

theorem Trail.switch (h : Trail m B X v n) (e : 0 < i) (l : i<j)
    (p : top m j ≤ n) (a : Across m B m v 0 j) :
    ∃ E Y, NewSegment m B X v i E Y := by
  obtain ⟨Z,r,t,z⟩ := h.turn a p
  let k := blk Z r 0
  let n := Station.turn m j
  let Y := out k
  let A := page Y (Station.ramp k) (top m i)
  let E := add B v n A
  have d := h.getRamp p (e.trans l) t z
  have c : peak m i<n := skip_last l m
  have u : top m i<n := (Nat.lt_succ_self _).trans c
  have h' : n<top m j := (Nat.lt_succ_self _).trans_eq (turn_succ _ _)
  have g := h.track.strict h' p
  have pos : 0<r.pivot := by rw [z.cut];decide
  have b : SameRows X Y ((B v).atN n) := t.kept_out pos 0 g
  have s : Front B E v n := front_add _ _ _ _
  have rise : Rise m E v i := by
    have v0 : (E v)=(B v).trim n := add_prev ..
    have v1 : E (v+1)=A := add_end ..
    refine ⟨e,by rw [v0];exact c,?_,?_⟩
    · intro x a h
      rw [v1]
      apply (d.vertical a (h.trans_lt u)).congr
      · intro j l
        exact s.symm.addr _ (by omega)
      exact fun _ _ => rfl
    intro x a h
    rw [v1]
    exact d.size a (h.trans_lt u)
  have seg : Segment m E Y (v+1) (top m i) := by
    refine ⟨rise.panel,?_⟩
    rw [show E (v+1)=A from add_end ..]
    exact ⟨d.runs u,(d.place ((show 0<2 by decide).trans (cell_pos ..) : 0<top m i) u).2,fun _ _ _ => rfl⟩
  have previous := h.move (Front.refl B v n) ((top_mono e).trans u.le) (h'.le.trans p) b d.block.out_std
  exact ⟨E,Y,t.strict pos 0,previous.adjoin seg d.c.symm,s.low c.le,rise,
    b.low (h.track.le c.le (h'.le.trans p))⟩

namespace NewSegment

variable (r : NewSegment m B X v i E Y)
include r

theorem room (l : 0<j) (t : j ≤ i) : Mark.prev (key m B v j) (key m E (v+1) j) := by
  rw [(r.previous.low ((top_mono t).trans (Nat.le_succ _))).stamp]
  exact prev_spot.mpr ⟨Nat.lt_succ_self _,l,
    (cell_mono t le_rfl).trans_lt r.station.old⟩

theorem inherit (t : j ≤ i) (p : Across m B m v x j) : Across m E m (v+1) x j := by
  have c := p.move (r.previous.low ((top_mono t).trans (Nat.le_succ _)))
  exact c.transfer (r.station.all t) (Nat.lt_succ_self _)

theorem rack (d : Rack m B v f n) (a : f n=i) : Rack m E (v+1) f n :=
  ⟨r.inherit ((d.le (Nat.zero_le _) le_rfl).trans_eq a) d.first,
    fun _ e => r.inherit ((d.le e le_rfl).trans_eq a) (d.step _ e)⟩

theorem ordinary (t : j ≤ i) (l : 0<j) :
    ∃ f : Move (key m B v j) (key m E (v+1) j), Arc m f := by
  rw [(r.previous.low ((top_mono t).trans (Nat.le_succ _))).stamp]
  exact ⟨_,along l le_rfl (r.station.all t)⟩

end NewSegment
end GapStudy.Station
