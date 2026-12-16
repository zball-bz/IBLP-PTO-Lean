import PanelCut.Advance

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

structure Projected (A : World) (k u t w v : A.N) : Prop where
  step : Step A u k w v
  smaller : Prune A t v
  blue : Blue A u k v
  endAt : tip A v=φ A k (tip A u)+width A k u t (tip A u)

namespace Prune
variable (d : Prune A s u) (h : Step A s k w t) (g : Gate A k u) (b0 : Blue A s k t)
include d h g b0

omit b0 in
theorem supplyOf : Supply A k u w := by
  have z := h.supply
  have y := d.bounds _ g.cut
  have r : q A u (P A k)=q A s (P A k) := by rw [q,q,d.raw]
  have u0 := h.reply.src.1.stem.parent _ (d.sub g.cut) g.pos
  have a := d.common.before _ (u0.lt.trans_le y)
  refine ⟨⟨?_,?_,?_⟩,z.raw,z.endAt.trans (congrArg _ r.symm),?_,?_⟩
  · intro i n l
    have e := z.low.point _ (d.sub n) l
    have f := d.common.before _ (l.trans_le y)
    exact ⟨e.marked,e.slot.trans (f.slot (d.sub n)),e.start.trans (f.start (d.sub n))⟩
  · intro i n p l
    have e := z.low.leg _ (d.sub n) p l
    have f := (d.common.before _ (l.trans_le y)).symm
    rw [Leg_iff] at e ⊢
    unfold part mid q at e ⊢
    rw [d.raw,f.slot n,f.start n]
    exact e
  · intro i n l c
    have v := (d.common.before _ (l.trans_le y)).symm
    rw [Rejoin,v.rho n c,e,d.raw]
    exact z.low.relay _ (d.sub n) l ((v.hot n).mp c)
  · rw [r];exact z.pending.trans (a.hot u0.left)
  intro v
  rw [r];exact (z.dest v).trans (a.rho u0.left (z.pending.mp v))

theorem collect (a : Prune A t v) (norm : Normalize A v)
    (endAt : tip A v=φ A k (tip A u)+width A k u v (tip A u))
    (ic : Icon A u v (tip A u) (φ A k (tip A u)))
    (p : hot A u (tip A u) → RunHot A k u v (tip A u))
    (c : ¬hot A u (tip A u) → ¬hot A v (φ A k (tip A u))) :
    Projected A k u t w v := by
  have r := h.reply
  have l : φ A k (tip A u)≤tip A v := le_self_add.trans_eq endAt.symm
  have f := d.front r g a l
  have z := d.live r.src
  have e := d.low_copy r g a l h.low
  have b : Blue A u k v := by
    intro i m pos x
    unfold midLen mid q
    rw [a.raw,d.raw]
    exact b0 i (d.sub m) pos (mt (d.choice m).first x)
  refine ⟨⟨norm,⟨?_,z,a.live r.out,g⟩,d.supplyOf h g,e⟩,a,b,
    endAt.trans (congrArg (_+·) (widths a.raw))⟩
  apply assemble g _ endAt
  · intro i n
    rcases (d.bounds i n).eq_or_lt with eq|lt
    · subst i
      have v0 := r.field d.endAt
      have prev : q A u (tip A u)=q A s (tip A u) := by rw [q,q,d.raw]
      have next : q A v (φ A k (tip A u))=q A t (φ A k (tip A u)) := by rw [q,q,a.raw]
      have t0 := r.src.1.stem.parent _ d.endAt (g.pos.trans_le f.cut)
      refine ⟨ic,fun _ => d.lastLeg r g b0 a l ic,fun x => (f.cut.not_gt x).elim,?_,?_,
        fun _ => p,fun _ => c⟩
      · rw [next,prev];exact v0.root
      rw [next,prev,f.amount t0.left t0.lt];exact v0.high
    exact f.field n lt
  rw [a.raw,d.raw];exact r.track.raw

def coldBoard (A : World) (k u t : A.N) :=
  trim A t (φ A k (tip A u)) (slot A u (tip A u)) (flag A u (tip A u)) 0 0

theorem cool (e : ¬hot A u (tip A u)) : Projected A k u t w (coldBoard A k u t) := by
  have z := h.reply.track.icon d.endAt
  have a := trim_correct h.reply.out.1.stem z.marked (slot A u (tip A u)) (flag A u (tip A u)) 0 0
  let v := coldBoard A k u t
  have c : ¬hot A v (φ A k (tip A u)) := fun t => a.endAt.hot.mp t rfl
  have y := endpoint_flag a.endAt
  have r : Change A t v (φ A k (tip A u)) := by
    rcases d.tail.change with ⟨q,b⟩|⟨j,x,_⟩|⟨j,x,b,_⟩
    · exact .inl ⟨y.1.trans (q.trans z.slot.symm),y.2.trans (b.trans z.start.symm)⟩
    · exact .inr (.inl ⟨fun l => j (z.slot.symm.trans l),y.1.trans x,c⟩)
    exact .inr (.inr ⟨z.slot.trans j,y.1.trans x,y.2.mpr b,c⟩)
  exact d.collect h g b0 (a.prune z.marked r (fun t => (c t).elim)) a.canon
    (by rw [width_cold e,add_zero];exact a.tip)
    ⟨a.endAt.marked,y.1,y.2⟩ (fun u => (e u).elim) (fun _ => c)

#print axioms collect
#print axioms cool
end Prune

end
end GapStudy.ThreeSort.Local.Arith.Moves

