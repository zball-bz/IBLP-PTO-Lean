import PanelA.Columns

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! The numerical part of moving a closed relay, including the final
column and the first point in each moved interval. -/
variable {A : World} {s t u v w x y z i j k b r l n m a c : A.N}

theorem Reply.rayPair (d : Reply A s k t) (r : Ray A s y y b) (l : base A k≤y)
    (h : j≤midLen A k s t y) (slot0 : slot A t (part A k s t y (j+1))=0) :
    hot A t (φ A k b+j) ∧ part A k s t y (j+1)≤rho A t (φ A k b+j) := by
  have v := d.rayWidth r l
  obtain ⟨n,z,u⟩ := r.active
  have p := d.track.pass b n v.1 z
  have a := h.trans_eq v.2.symm
  have g := (p.active _ a).mpr ((d.rayMark r l h).trans slot0)
  have b0 := p.head j a g
  have f := d.src.1.link _ n z
  have e := r.info d.src.1
  refine ⟨g,?_⟩
  rcases h.eq_or_lt with eq|w
  · rw [b0.2 (eq.trans v.2.symm),eq,partEnd]
    exact d.gate.mono e.1 (f.dest d.src.1).1 u
  rw [b0.1 (w.trans_eq v.2.symm),d.toSide n v.1 z]
  rcases r.cases d.src.1 with eq|⟨_,t'⟩
  · rw [eq]
  have k := d.rayWidth t' l
  rw [d.partEq f.source k.1 ((succ_le.mpr w).trans_eq k.2.symm)]
  have a := d.part_before e.1 e.2.1 (succ_le.mpr w)
  have z := d.gate.strict e.1 t'.active.1 (t'.info d.src.1).2.2.2.2
  exact ((a.trans z).le.trans (add_right_more _ _ _))

theorem carry_ray (A : World) (s k t y j b : A.N) :
    Reply A s k t → Ray A s y y b → base A k≤y → j≤midLen A k s t y →
      slot A t (part A k s t y (j+1))=0 →
      Ray A t (part A k s t y (j+1)) (part A k s t y (j+1)) (φ A k b+j) := by
  refine strong5 (F:=fun A s k t y j b => Reply A s k t → Ray A s y y b → base A k≤y → j≤midLen A k s t y →
      slot A t (part A k s t y (j+1))=0 →
      Ray A t (part A k s t y (j+1)) (part A k s t y (j+1)) (φ A k b+j))
    (by intros;route_form) A s k t y j ?_ b
  intro b ih d r l h slot0
  obtain ⟨n,z,_⟩ := r.active
  have a := d.rayWidth r l
  have y0 := d.src.1.stem.bounded _ n
  have j0 := h.trans_eq (d.rayPad r l).symm
  obtain ⟨u,v⟩ := d.rayPair r l h slot0
  rcases r.cases d.src.1 with f|⟨_,w⟩
  · apply Ray.one (d.rayOn r l h) u v
    rw [d.center a.1 y0 j0,d.toSide n a.1 z,f]
  have c := d.rayWidth w l
  have b0 := d.src.1.link _ n z
  apply Ray.more (d.rayOn r l h) u v
  rw [d.piv a.1 y0 j0,d.toSide n a.1 z,d.partEq b0.source c.1 (h.trans_eq c.2.symm)]
  exact ih _ b0.pLt d w l h slot0


namespace Reply
variable (d : Reply A s k t)
include d

theorem carryRay (r : Ray A s y y b) (l : base A k≤y) (h : j≤midLen A k s t y)
    (slot0 : slot A t (part A k s t y (j+1))=0) :
    Ray A t (part A k s t y (j+1)) (part A k s t y (j+1)) (φ A k b+j) :=
  carry_ray _ _ _ _ _ _ _ d r l h slot0

theorem carryLast (r : Ray A s y y b) (l : base A k≤y) :
    Ray A t (φ A k y) (φ A k y) (φ A k b+midLen A k s t y) := by
  have e := r.info d.src.1
  have g : slot A t (part A k s t y (midLen A k s t y+1))=0 := by
    rw [partEnd,(d.track.icon e.1).slot,e.2.2.1]
  have s := d.carryRay r l le_rfl g
  rwa [partEnd] at s

theorem atFirst (r : Ray A s y y b) :
    Ray A t (part A k s t y 1) (part A k s t y 1) (φ A k b) := by
  have e := r.info d.src.1
  rcases lt_or_ge y (base A k) with l|l
  · rw [d.partFirst e.1 e.2.1 l]
    exact d.fixedRay r l
  have v := (d.track.allLeg e.1 e.2.1).first e.2.2.1
  have z := d.carryRay r l (zero_bound _ _) (by rw [zero_add];exact v)
  rwa [add_zero,zero_add] at z

#print axioms carryRay
#print axioms carryLast
#print axioms atFirst
end Reply

end
end GapStudy.ThreeSort.Local.Arith.Moves
