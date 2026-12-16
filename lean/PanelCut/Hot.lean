import PanelCut.Collect

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

structure Portion (A : World) (k s t u v : A.N) : Prop where
  source : Prune A s u
  old : Reply A s k t
  cut : P A k≤tip A u
  active : hot A u (tip A u)
  part : Prune A t v
  endAt : tip A v=φ A k (tip A u)+width A k u t (tip A u)
  endSlot : slot A v (tip A v)=slot A t (tip A v)
  endStart : start A v (tip A v) ↔ start A t (tip A v)
  link : hot A v (tip A v)
  origin : rho A v (tip A v)=φ A k (rho A u (tip A u))

namespace Portion
variable (d : Portion A k s t u v)
local notation "I" => tip A u
local notation "W" => width A k u t (tip A u)
include d
theorem burns : hot A s I := (d.source.tail.pending d.active).1
theorem orig : RunHot A k s t I :=
  d.old.track.pass _ d.source.endAt d.cut d.burns
theorem len : W=0 ∨ W=width A k s t I := (d.source.newDest d.old d.active).2
theorem le : W≤width A k s t I :=
  d.len.elim (fun k => k.trans_le (zero_bound _ _)) Eq.le
theorem small : W≤Moves.len A (pad A k I) := d.le.trans (d.old.track.distance d.source.endAt d.cut)

theorem endMark : hot A t (tip A v) := (d.part.tail.pending d.link).1

theorem keep (h : j≤W) :
    on A v (φ A k I+j) ∧
    slot A v (φ A k I+j)=slot A t (φ A k I+j) ∧
    (start A v (φ A k I+j) ↔ start A t (φ A k I+j)) ∧
    (hot A v (φ A k I+j) ↔ hot A t (φ A k I+j)) := by
  have z := d.orig.on j (h.trans d.le)
  rcases h.eq_or_lt with eq|e
  · rw [eq,←d.endAt]
    exact ⟨d.part.last,d.endSlot,d.endStart,iff_of_true d.link d.endMark⟩
  have y : φ A k I+j<tip A v := (add_lt_add_right e _).trans_eq d.endAt.symm
  have b := d.part.common.before _ y
  exact ⟨b.on.mp z,(b.slot z).symm,(b.start z).symm,(b.hot z).symm⟩

theorem side_slot (l : j≤Moves.len A (pad A k I)+1) :
    slot A v (side A k I j)=slot A t (side A k I j) := by
  obtain ⟨a,b⟩ := d.old.sideBefore d.source.endAt d.cut d.burns l
  have z := b.trans_le ((add_right_more _ _ _).trans_eq d.endAt.symm)
  exact ((d.part.common.before _ z).slot a).symm

theorem image : Icon A u v I (φ A k I) := by
  have q := d.keep (zero_bound _ _)
  rw [add_zero] at q
  have a := d.old.track.icon d.source.endAt
  have b := d.source.tail.change.active d.active
  exact ⟨q.1,q.2.1.trans (a.slot.trans b.1.symm),q.2.2.1.trans (a.start.trans b.2.symm)⟩

theorem run : RunHot A k u v I := by
  rw [RunHot_iff,widths d.part.raw]
  constructor
  · rcases d.len with e|e
    · exact .inl e
    rw [e];exact d.orig.wide
  refine ⟨fun _ h => (d.keep h).1,?_,?_,?_⟩
  · intro j p h
    have b := (d.keep h).2
    rw [b.1,b.2.1,d.side_slot ((h.trans d.small).trans le_self_add)]
    exact d.orig.new _ p (h.trans d.le)
  · intro j h
    rw [(d.keep h).2.2.2,d.side_slot (add_le_add_left (h.trans d.small) _)]
    exact d.orig.active _ (h.trans d.le)
  intro j h a
  constructor
  · intro l
    have y : φ A k I+j<tip A v := (add_lt_add_right l _).trans_eq d.endAt.symm
    rw [(d.part.common.before _ y).symm.rho (d.keep h).1 a]
    exact (d.orig.head _ (h.trans d.le) ((d.keep h).2.2.2.mp a)).1 (l.trans_le d.le)
  intro z
  rw [z,←d.endAt,d.origin]

#print axioms run
end Portion

end
end GapStudy.ThreeSort.Local.Arith.Moves
