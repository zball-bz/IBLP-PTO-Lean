import PanelStair.Geometry

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! The first row of a closed staircase is visible. All rows are
copied. The renewed staircase is marked by the same slot number. -/
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
variable {a : A.N}

abbrev sealedAt (A : World) (s x : A.N) :=
  put A s x (slot A s (tip A s)+1) 0 0 0
theorem sealedAt_def : DefBinary sealedAt := by
  intro Γ s x a b
  exact put_def a b (add_def (slot_def a (tip_def a)) one_def) zero_def zero_def zero_def

namespace Stair
variable (d : Stair A s a u m x)
include d

theorem enough : nxt A s≤size A x := le_self_add.trans_eq d.length.symm

theorem written : Written A s x (slot A s (tip A s)+1) 0 0 0 (sealedAt A s x) :=
  put_entry d.prefix0 d.enough _ _ _ _

theorem tack (w : Stem A s) : Tack A s (sealedAt A s x) := by
  apply d.written.tack w d.prefix0
  have h := d.parent w
  rwa [laterRow,add_zero] at h

theorem silent (w : Live A s) (cold : ¬hot A s (tip A s)) : Silent A s (sealedAt A s x) := by
  have a := d.tack w.1.stem
  have f := d.written
  have idle := fun h => f.hot.mp h rfl
  refine ⟨w,⟨?_,a.covers w (by rw [f.rows];exact d.refs w.1.stem),
    by rw [f.rows];exact d.real⟩,f.norm,a,idle⟩
  apply a.route w.1
  · rw [f.rows];exact d.enough
  · exact .inr (f.slot.trans (add_one A _))
  · exact fun t => (f.start.mp t rfl).elim
  · exact fun h => (cold h).elim
  exact fun h => (idle h).elim

theorem survey (g : Gate A k (sealedAt A s x)) (r : Receipt A s k t)
    (h : slot A s u=1) (z : ¬hot A s (tip A s)) (b0 : Blue A s k t) :
    Survey A k s t a u m x := by
  have p := g.sub
  rw [d.written.rows] at p
  exact ⟨d,r,h,z,p,b0⟩
end Stair

namespace Survey
variable (d : Survey A k s t a u m x)
local notation "M" => seatSize A k s t m
local notation "Y" => seatTable A k s m
include d

theorem moved : Stair A t (φ A k a) (φ A k u) M Y := moved_stair _ _ _ _ _ _ _ _ d
theorem endAt : tip A t=φ A k (tip A s) := d.got.cold d.cold
theorem endSlot : slot A t (tip A t)=slot A s (tip A s) := by
  rw [d.endAt];exact (d.got.icon d.got.src.1.stem.top).slot
theorem quiet : ¬hot A t (tip A t) := mt d.got.tipHot.mp d.cold
theorem after : Silent A t (sealedAt A t Y) := d.moved.silent d.got.out d.quiet
theorem continues (z : shut A s a (tip A s)) : shut A t (φ A k a) (tip A t) := by
  have q := d.stair.firstEdge.left
  rw [d.endAt]
  exact d.got.quiet q d.got.src.1.stem.top (d.got.src.1.stem.max _ q) z

theorem step (g : Gate A k (sealedAt A s x)) (p : Supply A k (sealedAt A s x) w)
    (b : LowCopy A k s w t) : Step A (sealedAt A s x) k w (sealedAt A t Y) := by
  have y := d.moved.written
  unfold sealedAt at y
  rw [d.endSlot] at y
  have h : Written A t Y (slot A s (tip A s)+1) 0 0 0 (sealedAt A t Y) := by
    unfold sealedAt;rw [d.endSlot];exact y
  exact copied_silent (d.stair.silent d.got.src d.cold) d.after d.stair.written h
    d.got g p b (by rw [d.stair.length])

#print axioms step
end Survey

end
end GapStudy.ThreeSort.Local.Arith.Moves
