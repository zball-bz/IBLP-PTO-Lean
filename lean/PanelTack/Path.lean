import PanelTack.Block

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

namespace Verified
variable (d : Verified A k)
include d

theorem low : base A k≤P A k := (order_of_block _ _ d).1
theorem room : P A k<size A (X A k) := (order_of_block _ _ d).2.1
theorem main : φ A k (P A k)=size A (Q A k)+1 := (order_of_block _ _ d).2.2.1
theorem old (l : i<base A k) : φ A k i=i := (order_of_block _ _ d).2.2.2.1 i l
theorem strict (a : CanSend A (ctrl A k) i) (b : CanSend A (ctrl A k) j) (l : i<j) :
    φ A k i<φ A k j := (order_of_block _ _ d).2.2.2.2 i j a b l

end Verified

namespace Receipt
variable (d : Receipt A s k t)
include d
theorem verified : Verified A k := ⟨d.realize,d.pos⟩
theorem rows : raw A t=front A k (nxt A s) := by
  rcases d.cap.eq_or_lt with e|e
  · exact (d.root e).2.1.trans ((front_physical _ _ _ d.verified d.cap).2.1 e).symm
  rw [front,nxt,add_tsub_cancel_right];exact (d.old e).track.raw

theorem endLine : nxt A t=φ A k (nxt A s) := by
  change size A (raw A t)+1=_
  rw [d.rows];exact (front_physical _ _ _ d.verified d.cap).1

theorem strict (m : on A s i) (n : on A s j) (l : i<j) :
    φ A k i<φ A k j := d.verified.strict (d.domain i m) (d.domain j n) l

theorem lt (m : on A s i) : φ A k i<φ A k (nxt A s) :=
  d.verified.strict (d.domain i m) (fun _ q => (d.cap.not_gt q).elim) (d.src.1.stem.below m)

theorem small : LowSide A k s t := by
  rcases d.cap.eq_or_lt with eq|l
  · exact (d.root eq).1
  exact (d.old l).track.low

theorem icon (m : on A s i) : Icon A s t i (φ A k i) := by
  rcases d.cap.eq_or_lt with eq|l
  · exact d.small.point _ m ((d.src.1.stem.below m).trans_eq eq.symm)
  exact (d.old l).track.icon m

theorem move (m : on A s i) (l : 0 < i) : Leg A k s t i := by
  rcases d.cap.eq_or_lt with eq|b
  · exact d.small.leg _ m l ((d.src.1.stem.below m).trans_eq eq.symm)
  exact (d.old b).track.allLeg m l

theorem arc (m : on A s i) (l : 0 < i) :
    Arc A t (φ A k (q A s i)) (mid A k s t i) (φ A k i) :=
  let g := d.src.1.stem.parent _ m l
  arc_exists A _ _ _ d.out.1.stem (d.icon g.left).marked (d.icon m).marked (d.strict g.left m g.lt)
theorem path (g : edge A s i j) : Arc A t (φ A k i) (mid A k s t j) (φ A k j) := by
  have p := d.arc g.right ((zero_bound _ _).trans_lt g.lt)
  rwa [g.qeq] at p

theorem narrow (m : on A s i) (l : 0 < i) (a : i<base A k) : midLen A k s t i=0 := by
  have f := (d.move m l).fixed (a.trans_le d.verified.low) a.le
  have e := (d.arc m l).head
  change edge A t _ (part A k s t i 1) at e
  rw [f] at e
  apply arc_single _ _ _ _ d.out.1.stem
  rw [d.verified.old a];exact e

theorem single (e : edge A s i j) (a : midLen A k s t j=0) :
    edge A t (φ A k i) (φ A k j) := by
  have b := (d.arc e.right ((zero_bound _ _).trans_lt e.lt)).head
  change edge A t (φ A k (q A s j)) (part A k s t j 1) at b
  have e0 := Reply.partEnd A k s t j
  rw [a,zero_add] at e0
  rwa [e.qeq,e0] at b

theorem high (r : Ray A s y y i) (l : base A k≤y) : P A k<nxt A s :=
  lt_of_le_of_ne d.cap (fun g => l.not_gt (r.active.2.2.trans_lt
    (d.hotBelow _ r.active.1 r.active.2.1 ((d.src.1.stem.below r.active.1).trans_eq g.symm)).2))

#print axioms endLine
#print axioms high
end Receipt

end
end GapStudy.ThreeSort.Local.Arith.Moves
