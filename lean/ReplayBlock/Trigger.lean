import ReplayBlock.Archive

/-! What has to be checked at the actual command row. The caller
is used only below the chosen cut. No information in a stored
branch above this cut enters these hypotheses. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {m n v i j x : ℕ} {B E : Book} {D : Layout m} {p q w : Position m}

namespace Layout
variable (D : Layout m)
abbrev src := key m D.caller D.base D.col
abbrev tgt := key m D.caller D.land D.atCol
abbrev index := cell m D.col D.grade
abbrev atStart := (D.caller D.base).atN (cell m D.col 0)

theorem bound : D.index ≤ top m D.col := cell_mono le_rfl D.small
theorem atPos : 0<D.atCol := D.positive.trans_le (D.reindex.grows _)

end Layout

structure Trigger (w : Position m) (D : Layout m) : Prop where
  block : AtBlock D.block
  go : IBLP.Shift.R (out D.block) < IBLP.Shift.R w.X
  room : w.first ≤ D.block.X.length
  before : SameRows w.X (out D.block) (w.first-1)
  input : SameRows w.X D.block.X (w.first-1)
  root : D.block.X.length ≤ D.block.φ D.block.P
  first : w.first ≤ D.block.φ D.atStart
  cut : D.block.P=(D.caller D.base).atN D.index
  earlier : ∀ v, v<D.base → ∀ t, t<(D.caller v).stop → (D.caller v).atN t<D.block.A
  old : Rim m D.caller (out D.block) D.land (wall m D.atCol+D.grade)
  map : ∀ x, x<D.index → (D.caller D.land).atN (span m D.reindex x)=
    D.block.φ ((D.caller D.base).atN x)
  low : ∀ ⦃t r i j f⦄, Direct m D.caller t r i D.base j f → cell m j t < D.index →
    Sent m D.caller D.base D.land D.reindex t r i j f

namespace Trigger
variable (d : Trigger w D) (a : Host w D.src p)

theorem shared (a : Host w D.src p) : Front p.archive D.caller D.base (top m D.col) :=
  Front.of_stamp (p.seen.prior a.uses).same.symm

include d a

theorem mounted : Mounted D p.archive p.u := by
  have e := p.seen.prior a.uses
  have b : D.base ≤ p.u := e.atMost
  have t : top m D.col ≤ (p.archive D.base).stop := e.length
  have z := shared a
  have r : (p.archive p.u).atN (p.archive p.u).stop < D.block.X.length := by
    rw [p.saved_last]; exact a.small.place.trans_le d.room
  have h := p.oldPath d.block.std (a.small.localRows.trans
    (d.input.low (Nat.le_pred_of_lt a.small.place)))
  refine ⟨b,h,r,t,⟨?_,z.old,Nat.le_add_right _ _,D.reindex.strict,
    fun _ => D.reindex.zero,D.atPos,D.tail,d.old,?_,?_⟩⟩
  · have g := h.drop b
    have l : endAt p.archive p.u (p.archive p.u).stop D.base=(p.archive D.base).stop := by
      rcases b.eq_or_lt with e|e
      · rw [endAt,if_pos e,e]
      rw [endAt,if_neg e.ne]
    rw [l] at g
    refine ⟨d.block,g,d.cut.trans (z.addr _ D.bound).symm,D.small.trans (Nat.le_succ _),
      D.bound.trans t,(h.belowOld b l.ge).trans_lt r,?_,.inl D.positive⟩
    intro v l x y
    rw [z.old _ l] at y ⊢
    exact d.earlier _ l _ y
  · intro x h
    rw [z.addr _ (h.le.trans D.bound)]
    exact d.map _ h
  intro t r i j f h p
  exact d.low (h.move (z.low (p.le.trans D.bound))) p

theorem advance : w.first≤D.block.φ p.first := by
  rcases a.uses with e|e
  · have j : D.atStart=p.first := by
      have l : (D.caller D.base).atN (cell m D.col 0) =
          (p.archive D.base).atN (cell m D.col 0) :=
        ((shared a).addr _ (cell_mono le_rfl (Nat.zero_le _))).symm
      have y : D.base = p.u := congrArg Mark.level e
      have z : D.col = p.c 0 := congrArg Mark.column e
      rw [y,z] at l
      unfold Layout.atStart
      rw [y,z,l,p.saved_first]
    rw [←j];exact d.first
  have q : Earlier D.src (key m p.archive p.u (p.c 0)) := by rw [←p.saved];exact e
  have y := (d.mounted a).path.position q p.seen.length
  change (p.archive D.base).atN (top m D.col) < _ at y
  rw [p.saved_first] at y
  have g := (d.mounted a).seam.src
  have t : D.block.P < p.first := (g.high D.bound (d.mounted a).wide).trans_lt y
  exact (d.room.trans d.root).trans (YNext.Exact.blocks_ordered d.block le_rfl t (Nat.zero_le _)).le

theorem clone :
    Clone w D.src D.image D.block p (d.mounted a).replica := by
  have h := d.mounted a
  exact ⟨rfl,h.chart.toRouting.covers p.seen,h.image,le_rfl,h.high,h.exit,fun _ => h.entry,
    (d.advance a).trans_eq h.entry.symm⟩

#print axioms clone
end Trigger
end GapStudy.Station
