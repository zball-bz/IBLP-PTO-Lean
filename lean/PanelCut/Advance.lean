import PanelCut.Restart

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Along an unchanged prefix every lower edge and every inserted
member has the same local data. No clause is needed above the cut. -/
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
namespace Continues
variable (a : Continues A k s t u v n)
include a

theorem field (g : on A u i) (l : i<n) : Field A k u v i := by
  have x := a.left.before _ l
  have m := x.on.mpr g
  have z := a.below m l
  have y := a.right.before _ z
  have h := a.old.field m
  have r := h.icon.marked
  refine ⟨⟨y.on.mp r,(y.slot r).symm.trans (h.icon.slot.trans (x.slot m)),
    (y.start r).symm.trans (h.icon.start.trans (x.start m))⟩,?_,?_,?_,?_,?_,?_⟩
  · intro p
    have u0 : ∀ j, part A k u v i j=part A k s t i j := by
      intro j;rw [part,part,a.interval m p l,a.left.q p l]
    have v0 := a.old.first_le m p
    have j0 := a.right.before _ (v0.trans_lt z)
    have w0 : on A t (part A k s t i 1) := (a.old.arc m p).head.right
    refine ⟨?_,?_,?_⟩
    · rw [u0,←j0.slot w0,←x.slot m]
      exact (h.leg p).first
    · rw [←x.start m,a.left.q p l]
      exact fun e => a.right.shut z ((h.leg p).cont e)
    rw [u0];exact (h.leg p).fixed
  · intro b c
    have active := (x.hot m).mpr c
    have p := (zero_bound _ _).trans_lt (a.old.src.1.link _ m active).pLt
    rw [Rejoin,←x.rho m active,a.left.e p l]
    exact a.right.ray a.old.out.1 (h.small b active) z
  · intro e
    rw [a.right.q (a.old.gate.positive e.ge) z,
      a.left.q (a.old.gate.pos.trans_eq e.symm) l]
    exact h.root e
  · intro p
    have j := a.old.gate.pos.trans p
    have v0 := a.old.src.1.stem.parent _ m j
    rw [a.right.q (a.old.gate.positive p.le) z,a.left.q j l,
      a.amount v0.left (v0.lt.trans l)]
    exact h.high p
  · exact fun p z => a.run m p ((x.hot m).mpr z) l
  rw [←x.hot m,←y.hot r];exact h.idle

#print axioms field
end Continues

namespace Prune
variable (d : Prune A s u) (h : Reply A s k t) (g : Gate A k u)
include d h g

theorem front (a : Prune A t v) (l : φ A k (tip A u)≤tip A v) :
    Continues A k s t u v (tip A u) :=
  ⟨h,d.bounds _ g.cut,d.common.agree,a.common.agree.through l,a.stem h.out.1.stem⟩

theorem low_copy (a : Prune A t v) (l : φ A k (tip A u)≤tip A v)
    (p : LowCopy A k s w t) : LowCopy A k u w v := by
  intro i e
  have z := h.gate.mono h.gate.cut d.endAt (d.bounds _ g.cut)
  exact (p i e).trans (a.common.before _ (e.trans_le (z.trans l)))

theorem lastLeg (blue : Blue A s k t) (a : Prune A t v) (l : φ A k (tip A u)≤tip A v)
    (c : Icon A u v (tip A u) (φ A k (tip A u))) : Leg A k u v (tip A u) := by
  have hi := d.bounds _ g.cut
  have z := g.pos.trans_le hi
  have f := h.track.allLeg d.endAt z
  have ne : part A k u v (tip A u) 1=part A k s t (tip A u) 1 := by
    unfold part mid q;rw [d.raw,a.raw]
  refine ⟨?_,?_,fun e => (hi.not_gt e).elim⟩
  · intro x
    rw [ne]
    rcases (h.first_le d.endAt z).eq_or_lt with y|y
    · rw [y,c.slot,x]
    have old : slot A s (tip A u)=0 := by
      by_contra q
      have j := Reply.partEnd A k s t (tip A u)
      rw [blue _ d.endAt z q,zero_add] at j
      exact y.ne j
    have p := a.common.before _ (y.trans_le l)
    exact (p.slot (h.arc d.endAt z).head.right).symm.trans (f.first old)
  intro e
  have j := mt (d.tail.change.keep (h.src.1.stem.begins _ d.endAt)) e
  unfold Moves.q;rw [d.raw]
  intro r t0 lo p
  rcases p.eq_or_lt with eq|lt
  · rw [eq];exact mt c.start.mp e
  have e := a.common.before _ (lt.trans_le l)
  exact mt (e.symm.start t0).mp (f.cont j r (a.sub t0) lo lt.le)

#print axioms lastLeg
end Prune

end
end GapStudy.ThreeSort.Local.Arith.Moves
