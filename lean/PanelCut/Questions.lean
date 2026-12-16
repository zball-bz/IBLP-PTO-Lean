import PanelCut.Preserve

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Every admissible question on a projection can be posed on the
older, longer route with exactly the same numerical supplier. -/
variable {A : World} {s t u v w x y z i j k b r l n m a c : A.N}

theorem raw_width (a : raw A s=raw A u) (b : raw A t=raw A v) (d : Identical A s u i)
    (n : on A s i) (k) : width A k s t i=width A k u v i := by
  by_cases h : hot A s i
  · rw [width_hot h,width_hot ((d.hot n).mp h),d.rho n h]
    unfold midLen mid q;rw [a,b]
  rw [width_cold h,width_cold (mt (d.hot n).mpr h)]

namespace Prune
variable (d : Prune A s t)
include d
theorem gate (w : Route A s) (g : Gate A k t) : Gate A k s := by
  have z := d.bounds _ g.cut
  refine ⟨g.realize,g.pos,by rw [←d.raw];exact g.sub,d.sub g.cut,?_,d.sub g.first,?_,?_⟩
  · intro i n l h
    exact g.domain _ (d.inside n (h.le.trans z)) l h
  · intro i n l b h
    have v := d.inside n (b.trans z)
    exact g.shut i v l b ((d.choice v).keep (w.stem.begins i n) h)
  intro i n b l h
  exact g.marked i (d.inside n (l.le.trans z)) b l
    ((d.common.before _ (l.trans_le z)).hot n |>.mp h)

theorem low (g : Gate A k t) (q0 : LowSide A k t u) : LowSide A k s u := by
  have z := d.bounds _ g.cut
  constructor
  · intro i n l
    have e := q0.point i (d.inside n (l.le.trans z)) l
    have v := d.common.before _ (l.trans_le z)
    exact ⟨e.marked,e.slot.trans (v.slot n).symm,e.start.trans (v.start n).symm⟩
  · intro i n h l
    have e := q0.leg i (d.inside n (l.le.trans z)) h l
    have v := d.common.before _ (l.trans_le z)
    have k0 : Leg A k t u i := e
    rw [Leg_iff] at k0 ⊢
    unfold part mid q at k0 ⊢
    rw [d.raw,←v.slot n,←(v.start n)] at k0
    exact k0
  intro i n l h
  have v := d.common.before _ (l.trans_le z)
  have e0 := q0.relay i (d.inside n (l.le.trans z)) l ((v.hot n).mp h)
  rw [Rejoin,←v.rho n h,e,d.raw] at e0
  exact e0

theorem supply (w : Route A s) (g : Gate A k t) (z : Supply A k t u) :
    Supply A k s u := by
  have c := w.stem.parent _ (d.sub g.cut) g.pos
  have v := d.common.before _ (c.lt.trans_le (d.bounds _ g.cut))
  have t0 : q A t (P A k)=q A s (P A k) := by rw [q,q,d.raw]
  have p := z.pending
  rw [t0] at p
  refine ⟨d.low g z.low,z.raw,z.endAt.trans (congrArg _ t0),p.trans (v.hot c.left).symm,?_⟩
  intro h
  have y := z.dest h
  rw [t0] at y
  exact y.trans (v.symm.rho (v.on.mp c.left) (p.mp h))

theorem newDest (h : Reply A s k u) (z : hot A t (tip A t)) :
    closed A u (φ A k (rho A t (tip A t))) (φ A k (tip A t)+width A k t u (tip A t)) ∧
      (width A k t u (tip A t)=0 ∨ width A k t u (tip A t)=width A k s u (tip A t)) := by
  have r := (d.tail.pending z).2
  have e : midLen A k t u (rho A t (tip A t))=midLen A k s u (rho A t (tip A t)) := by
    unfold midLen mid q;rw [d.raw]
  rw [width_hot z,e]
  have g := Ray.info r h.src.1
  rcases lt_or_ge (rho A t (tip A t)) (base A k) with l|l
  · rw [h.narrow g.1 g.2.1 l,h.gate.old l,add_zero]
    exact ⟨h.fixedRay r l,.inl rfl⟩
  exact ⟨h.carryLast r l,.inr (h.rayWidth r l).2.symm⟩

#print axioms gate
#print axioms supply
#print axioms newDest
end Prune

end
end GapStudy.ThreeSort.Local.Arith.Moves
