import PanelTack.Relative

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
namespace Receipt
variable (d : Receipt A s k t) (a : Agrees A s u (nxt A s))
  (b0 : Agrees A t v (nxt A t)) (z0 : Stem A v)
include d

theorem earlier (m : on A s i) : φ A k i<nxt A t := (d.lt m).trans_eq d.endLine.symm

include a b0 z0
theorem change (m : on A s i) (l : 0 < i) : mid A k u v i=mid A k s t i := by
  have g := d.arc m l
  have c := (b0.common (d.earlier m)).arc d.out.1.stem g le_rfl
  unfold mid
  rw [a.q l (d.src.1.stem.below m)]
  exact arc_calculate _ _ _ _ _ z0 c

theorem length (m : on A s i) : width A k u v i=width A k s t i := by
  have v0 := a.before _ (d.src.1.stem.below m)
  by_cases h : hot A s i
  · have p := (d.src.1.link _ m h).dest d.src.1
    rw [width_hot h,width_hot ((v0.hot m).mp h),←v0.rho m h,midLen,midLen,d.change a b0 z0 p.1 p.2.1]
  rw [width_cold h,width_cold (mt (v0.hot m).mpr h)]

theorem field (m : on A u i) (l : i<nxt A s) : Field A k u v i := by
  rcases d.cap.eq_or_lt with eq|lt
  · have h := l.trans_eq eq.symm
    have f := a.before _ l
    have z := f.on.mpr m
    have y := d.earlier z
    have x := b0.before _ y
    have c := d.icon z
    have p := c.marked
    refine ⟨⟨x.on.mp p,(x.slot p).symm.trans (c.slot.trans (f.slot z)),
      (x.start p).symm.trans (c.start.trans (f.start z))⟩,?_,?_,
      fun e => (h.ne e).elim,fun e => (h.asymm e).elim,
      fun e => (h.not_ge e).elim,fun e => (h.not_ge e).elim⟩
    · intro lo
      have g := d.move z lo
      have b : part A k u v i 1=part A k s t i 1 := by
        rw [part,part,d.change a b0 z0 z lo,a.q lo l]
      have e := d.arc z lo
      have o : part A k s t i 1≤φ A k i := e.le d.out.1.stem
        (by simpa only [zero_add] using add_le_add_left (zero_bound A (midLen A k s t i)) 1)
      have b1 := b0.before _ (o.trans_lt y)
      refine ⟨?_,?_,?_⟩
      · rw [b,←f.slot z,←b1.slot e.head.right];exact g.first
      · rw [←f.start z,a.q lo l];exact fun r => b0.shut y (g.cont r)
      rw [b];exact g.fixed
    intro _ q0
    have g := (f.hot z).mpr q0
    have i0 := (zero_bound _ _).trans_lt (d.src.1.link _ z g).pLt
    rw [Rejoin,←f.rho z g,a.e i0 l]
    exact b0.ray d.out.1 (d.small.relay _ z h g) y
  have t0 := b0
  rw [d.endLine] at t0
  exact (Continues.field ⟨d.old lt,d.cap,a,t0,z0⟩ m l)

#print axioms field
end Receipt

end
end GapStudy.ThreeSort.Local.Arith.Moves
