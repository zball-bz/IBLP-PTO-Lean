import PanelA.Physical

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m a c : A.N}

theorem Gate.le (a : Gate A k s) : base A k≤P A k := (gate_basics A k s a).1
theorem Gate.main (a : Gate A k s) : φ A k (P A k)=size A (Q A k)+1 :=
  (gate_basics A k s a).2.1
theorem Gate.old (a : Gate A k s) (l : i<base A k) : φ A k i=i :=
  (gate_basics A k s a).2.2.1 i l
theorem Gate.disjoint (a : Gate A k s) (b : P A k ≤ i) (l : i<j) :
    φ A k i+len A (pad A k i)<φ A k j := (gate_basics A k s a).2.2.2 i j b l
theorem Gate.strict (a : Gate A k s) (m : on A s i) (n : on A s j) (l : i<j) :
    φ A k i<φ A k j := physical_strict _ _ _ _ _ a m n l
theorem Gate.mono (a : Gate A k s) (m : on A s i) (n : on A s j) (l : i≤j) :
    φ A k i≤φ A k j := l.eq_or_lt.elim (fun t => (congrArg _ t).le) (fun e => (a.strict m n e).le)
theorem Gate.hotBelow (d : Gate A k s) (a : Route A s) (n : on A s i)
    (z : hot A s i) (l : i<P A k) : e A s i<base A k ∧ rho A s i<base A k := by
  have h := a.link _ n z
  obtain ⟨j,u,g,v,r⟩ := h.opens
  have y := g.trans_le (le_of_not_gt fun t => d.shut j u t (v.trans l.le) r)
  exact ⟨y,(h.dest a).2.2.2.1.trans_lt y⟩

theorem Track.allLeg (h : Track A k s t) (n : on A s j) (v : 0<j) : Leg A k s t j :=
  (lt_or_ge j (P A k)).elim (h.low.leg j n v) (h.move j n)

namespace Reply
variable (d : Reply A s k t)
include d

theorem last : P A k≤tip A s := d.src.1.stem.max _ d.gate.cut
theorem arc (n : on A s j) (v : 0<j) :
    Arc A t (φ A k (q A s j)) (mid A k s t j) (φ A k j) := by
  have u := d.src.1.stem.parent j n v
  exact arc_exists A _ _ _ d.out.1.stem (d.track.icon u.left).marked
    (d.track.icon n).marked (d.gate.strict u.left n u.lt)
theorem arcAlong (f : edge A s x y) :
    Arc A t (φ A k x) (mid A k s t y) (φ A k y) := by
  have h := d.arc f.right ((zero_bound _ _).trans_lt f.lt)
  rwa [f.qeq] at h

theorem hotPad (n : on A s i) (h : P A k ≤ i) (a : hot A s i) :
    pad A k i=mid A k s t (e A s i) := physical_pad _ _ _ _ _ d n h a

theorem toSide (n : on A s i) (h : P A k ≤ i) (a : hot A s i) (j : A.N) :
    side A k i j=part A k s t (e A s i) j := by
  have v := physical_origin A _ _ _ d.gate (d.gate.pos.trans_le h) (d.src.1.stem.bounded i n)
  rw [side,v.1,v.2,d.hotPad n h a,part,(d.src.1.link _ n a).source.qeq]

theorem hotArc (n : on A s i) (h : P A k ≤ i) (a : hot A s i) :
    Arc A t (φ A k (p A s i)) (pad A k i) (φ A k (e A s i)) := by
  rw [d.hotPad n h a]
  exact d.arcAlong (d.src.1.link _ n a).source

theorem piv (h : P A k ≤ i) (b : i≤size A (raw A s)) (l : j≤len A (pad A k i)) :
    p A t (φ A k i+j)=side A k i j := (physical_points _ _ _ _ _ _ d h b l).1
theorem center (h : P A k ≤ i) (b : i≤size A (raw A s)) (l : j≤len A (pad A k i)) :
    e A t (φ A k i+j)=side A k i (j+1) := (physical_points _ _ _ _ _ _ d h b l).2
theorem pivot (h : P A k ≤ i) (b : i≤size A (raw A s)) :
    p A t (φ A k i)=φ A k (p A s i) := by
  have v := d.piv h b (zero_bound _ _)
  rw [add_zero,side,at_zero,(physical_origin A _ _ _ d.gate (d.gate.pos.trans_le h) b).1] at v
  exact v

theorem copyRoot : edge A t (φ A k (q A s (P A k))) (φ A k (P A k)) := by
  have a := d.src.1.stem.parent _ d.gate.cut d.gate.pos
  exact ⟨(d.track.icon a.left).marked,(d.track.icon a.right).marked,
    d.gate.strict a.left a.right a.lt,d.track.root⟩

theorem rootShort : midLen A k s t (P A k)=0 :=
  arc_single _ _ _ _ d.out.1.stem d.copyRoot

#print axioms hotArc
#print axioms pivot
end Reply

end
end GapStudy.ThreeSort.Local.Arith.Moves
