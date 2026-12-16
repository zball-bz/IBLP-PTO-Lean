import PanelA.Stretch

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! All widths along a closed chain which starts in the moved
region coincide. The width at an exit is that of the rho-edge. -/
variable {A : World} {s t u v w x y z i j k b r l n m a c : A.N}
namespace Reply
variable (d : Reply A s k t)
include d

theorem rayWidth (r : Ray A s y y b) (l : base A k≤y) :
    P A k≤b ∧ width A k s t b=midLen A k s t y := ray_width _ _ _ _ _ _ d r l

theorem rayPad (r : Ray A s y y b) (l : base A k≤y) :
    len A (pad A k b)=midLen A k s t y := by
  have a := d.rayWidth r l
  obtain ⟨n,h,_⟩ := r.active
  rw [d.hotPad n a.1 h]
  change midLen A k s t (e A s b)=_
  rcases r.cases d.src.1 with t|⟨_,r'⟩
  · rw [t]
  have q := d.rayWidth r' l
  exact (d.mid_length (d.src.1.link _ n h).source q.1).trans q.2

theorem wideWidth (n : on A s i) (z : hot A s i) (l : base A k≤rho A s i) :
    P A k ≤ i ∧ width A k s t i=len A (pad A k i) := by
  have r : Ray A s (rho A s i) (rho A s i) i := (d.src.1.link _ n z).stack
  have g := d.rayWidth r l
  exact ⟨g.1,g.2.trans (d.rayPad r l).symm⟩

theorem firstHot (n : on A s i) (l : P A k ≤ i) (z : hot A s i) :
    hot A t (φ A k i) := by
  have h := d.src.1.link _ n z
  have u := (d.track.pass _ n l z).active _ (zero_bound _ _)
  rw [add_zero,zero_add,d.toSide n l z] at u
  exact u.mpr ((d.track.allLeg h.source.right ((zero_bound _ _).trans_lt h.source.lt)).first h.boundary)

theorem lastHot (n : on A s i) (l : P A k ≤ i) (z : hot A s i) :
    hot A t (φ A k i+width A k s t i) := by
  have u := d.track.pass _ n l z
  rcases u.wide with v|v
  · rw [v,add_zero];exact d.firstHot n l z
  apply (u.active _ le_rfl).mpr
  have h := d.src.1.link _ n z
  rw [v,d.toSide n l z,d.hotPad n l z]
  change slot A t (part A k s t (e A s i) (midLen A k s t (e A s i)+1))=0
  rw [partEnd,(d.track.icon h.source.right).slot,h.boundary]

theorem tipHot : hot A t (tip A t) ↔ hot A s (tip A s) := by
  rw [d.track.tip]
  constructor
  · intro h
    apply Classical.byContradiction
    intro c
    rw [width_cold c,add_zero] at h
    exact d.track.idle _ d.src.1.stem.top d.last c h
  exact d.lastHot d.src.1.stem.top d.last

theorem tipRho (z : hot A s (tip A s)) : rho A t (tip A t)=φ A k (rho A s (tip A s)) := by
  have p := d.src.1.stem.top
  rw [d.track.tip]
  exact ((d.track.pass _ p d.last z).head _ le_rfl (d.lastHot p d.last z)).2 rfl

theorem firstRay (n : on A s b) (a : hot A s b) (l : P A k≤b)
    (m : on A s y) (u : y≤rho A s b) (sm : y<base A k) :
    Ray A t (φ A k y) (part A k s t (e A s b) 1) (φ A k b) := by
  have h := d.src.1.link _ n a
  have r := h.dest d.src.1
  have z := d.firstHot n l a
  have w := d.track.pass b n l a
  have q := w.head _ (zero_bound _ _) (by rw [add_zero];exact z)
  rw [add_zero,zero_add] at q
  apply Ray.one (d.track.icon n).marked z
  · rcases (zero_bound _ (width A k s t b)).eq_or_lt with eq|p
    · rw [q.2 eq];exact d.gate.mono m r.1 u
    have u0 := u.trans r.2.2.2.1
    have g : y<e A s b := lt_of_le_of_ne u0 (fun c => by
      have i : rho A s b<base A k := (r.2.2.2.1.trans_eq c.symm).trans_lt sm
      exact p.ne' (d.narrowWidth n a i))
    have j := d.src.1.stem.tight _ _ _ h.source m g
    rw [q.1 p,d.toSide n l a]
    exact (d.gate.mono m h.source.left j).trans (d.partAfter h.source).lt.le
  have g := d.center l (d.src.1.stem.bounded _ n) (zero_bound _ _)
  rwa [add_zero,zero_add,d.toSide n l a] at g

#print axioms rayWidth
#print axioms rayPad
#print axioms firstRay
end Reply

end
end GapStudy.ThreeSort.Local.Arith.Moves
