import ReplayBlock.Environment

namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
open YNext.Tower (Warp)
variable {m i j n s u v x y z l : ℕ} {B E : Book} {D : Layout m} {f : Fn} {a : Warp}

theorem raised_jump (p : Wire m B s u i u j f) :
    Agree (a i) (jump (a i) (a j)) (grow a a f) := by
  intro x l
  rcases l.eq_or_lt with rfl|t
  · rw [jump_at (a.lt (p.progress rfl)).le,grow_base,p.last]
  rw [jump_old _ t,grow_early (fun _ h => p.small rfl h) t]

namespace Mounted
variable (p : Mounted D B l)
local notation "P" => glued m B D.caller D.base D.land D.col D.grade
  (Page.stop (B D.base)) D.delay D.reindex D.block
include p

theorem origin : Front P (D.dest B) D.land ((B D.base).stop+reach m D.delay) := by
  refine ⟨?_,?_,?_⟩
  · intro t u
    exact (p.seam.front.old _ u).symm.trans (D.dest_prior _ u).symm
  · intro x h
    rw [D.dest_base,Page.at_trim _ (h.trans_eq (D.start_stop _).symm)]
  intro x h
  rw [D.dest_base,Page.row_trim _ (h.trans_eq (D.start_stop _).symm)]

theorem base_trail :
    Trail m (D.dest B) (out D.block) (D.level D.base) (D.dest B (D.level D.base)).stop := by
  rw [p.stop _ p.active,D.now,D.cols_base,shift_after D.tail ((wall_lt ..).le.trans p.wide)]
  have b := p.seam.trail (p.seam.src.path.long.trans (Nat.le_add_right ..))
  exact b.move p.origin b.long le_rfl (.refl b.end_room) b.std

theorem base_edge (h : Edge m B s u i v j f) (e : v≤D.base) (r : cell m j s≤(B v).stop) :
    SentEdge D B s u i v j f := by
  rcases e.eq_or_lt with eq|z
  · subst v
    have t : cell m (D.reindex j) s ≤ (B D.base).stop+reach m D.delay := by
      apply (cell_mono (D.offset_le j) (le_rfl : s≤s)).trans
      rw [cell_shift];omega
    rcases h.wire.levels.eq_or_lt with a|a
    · subst u
      unfold SentEdge
      rw [D.now,D.cols_base]
      exact ((p.seam.drift.here h r).move (p.origin.low t)).replace (raised_jump h.wire)
    unfold SentEdge
    rw [D.now,D.cols_base,D.fixed a,D.cols_old _ a,plain_apply]
    exact ((p.seam.drift.front h a r).move (p.origin.low t)).replace
      (fun _ _ => (grow_plain _ _ _).symm)
  have t := h.wire.levels.trans_lt z
  unfold SentEdge
  rw [D.fixed t,D.fixed z,D.cols_old _ t,D.cols_old _ z,plain_apply,plain_apply]
  exact (old_edge h (E:=D.dest B) (fun _ b => (D.fixed_page p.seam.prior (b.trans_lt z)).symm)).replace
    (fun j _ => (grow_plain plain f j).symm)

theorem base_chart : Chart D B D.base := by
  refine ⟨⟨p.seam.prior,fun _ e => p.stop _ (e.trans p.active),fun _ _ _ _ _ _ => p.base_edge⟩,
    p.base_trail,?_,?_⟩
  · intro u l i h r
    rcases l.eq_or_lt with l|l
    · subst u
      rw [D.now,D.cols_base]
      have z : span m D.reindex i≤(B D.base).stop+reach m D.delay := by
        have t := scaled_stop h D.reindex m
        rwa [shift_after D.tail ((wall_lt ..).le.trans p.wide)] at t
      exact (p.origin.addr _ z).symm.trans (p.seam.send _)
    rw [D.fixed l,D.cols_old _ l,D.fixed_page p.seam.prior l]
    exact (congrArg _ (span_id _ _)).trans (p.seam.src.quiet l (r l)).symm
  intro u i v j f l e _ d
  have z := (e.wire.terminal rfl).trans_le l
  rw [D.cols_old _ z,plain_inc] at d
  omega

#print axioms base_chart
end Mounted
end GapStudy.Station
