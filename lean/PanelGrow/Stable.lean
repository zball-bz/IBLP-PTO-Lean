import PanelGrow.Exit

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem first_only (A : World) : ∀ s r k t, Scan A s r k t → countNew A k s=0 →
    done A k (nxt A s)=pile A t (baseRow A k s) := by
  apply Arith.transfer (P:=fun A => ∀ s r k t, Scan A s r k t → countNew A k s=0 →
    done A k (nxt A s)=pile A t (baseRow A k s))
  · route_form
  intro s r k t d c
  have p := Ordinary.scanData d
  rw [countNew,len_std,pad_std,nxt_std,read_nums] at c
  have a : (blockAt k).pad (Ordinary.lengthAt s)=[] := List.length_eq_zero_iff.mp c
  rw [pile,append_std,actual_base d,read_code,done_std,nxt_std,Ordinary.output d.got,
    p.split p.lo,IBLP.WF030.Block.groupNil a,IBLP.WF030.Block.rowAt,a,
    IBLP.nativeEmpty]

namespace Scan
variable (d : Scan A s r k t)
include d

theorem no_extra (h : slot A s (center A r)≠0) : countNew A k s=0 :=
  d.size.trans (d.blue _ d.work.central.right
    ((zero_bound _ _).trans_lt d.work.central.lt) h)
theorem cold_center (h : slot A s (center A r)≠0) :
    center A (baseRow A k s)=φ A k (center A r) := by
  have e := Reply.partEnd A k s t (center A r)
  rw [←d.size,d.no_extra h,zero_add] at e
  exact d.cen.trans e
theorem stable (h : slot A s (center A r)≠0) :
    slot A t (center A (baseRow A k s))≠0 := by
  rw [d.cold_center h,(d.got.icon d.work.central.right).slot]
  exact h

theorem silent_step (h : slot A s (center A r)≠0)
    (g : Gate A k (shortStep A s r)) (q : Supply A k (shortStep A s r) w)
    (a : LowCopy A k s w t) :
    Step A (shortStep A s r) k w (shortStep A t (baseRow A k s)) := by
  have m := d.work.silent d.got.src h
  have p := d.top.silent d.got.out (d.stable h)
  have x := d.work.writes d.got.src
  have y := d.top.writes d.got.out
  have e := d.got
  have b : Icon A (shortStep A s r) (shortStep A t (baseRow A k s)) (nxt A s) (nxt A t) :=
    ⟨y.stamp.installed,y.slot_eq.trans (d.slot_eq.trans x.slot_eq.symm),iff_of_false y.cont x.cont⟩
  refine e.finish y.tack.early a q y.stamp.norm (e.arrived x.tack y.tack b m.ready p.ready g
    ?_ m.idle p.idle)
  rw [x.stamp.rows,y.stamp.rows,pile,append_size]
  exact (first_only A _ _ _ _ d (d.no_extra h)).symm

#print axioms silent_step
end Scan

end
end GapStudy.ThreeSort.Local.Arith.Moves
