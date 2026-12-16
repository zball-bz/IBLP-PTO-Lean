import PanelTack.Extend

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Reassemble a numerical step, also when the attached row is
followed by hidden rows. Positional and graph data can be kept at
the actual numerical images throughout. -/
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
namespace Receipt
variable (d : Receipt A s k t)
include d
theorem leg (left : Tack A s u) (right : Agrees A t v (nxt A t))
    (endAt : edge A v (tip A t) (φ A k (nxt A s))) (w0 : Route A v)
    (ic : Icon A u v (nxt A s) (φ A k (nxt A s))) : Leg A k u v (nxt A s) := by
  have q0 : φ A k (tip A s)≤tip A t := le_self_add.trans_eq d.tip_eq.symm
  have n := (d.icon d.src.1.stem.top).marked
  have z := right.before _ (d.out.1.stem.below n)
  refine ⟨?_,?_,fun a => (d.cap.not_gt a).elim⟩
  · intro a
    have b := arc_exists _ _ _ _ w0.stem (z.on.mp n) ic.marked (q0.trans_lt endAt.lt)
    have f := b.head
    rw [part,mid,left.last.qeq]
    rcases q0.eq_or_lt with eq|l
    · rw [eq] at f ⊢
      rw [w0.stem.unique f endAt,ic.slot,a]
    exact (w0.next _ _ f ((z.hot n).mp (d.startHot l))).2
  intro e
  rw [left.last.qeq]
  exact (right.shut (d.out.1.stem.below d.out.1.stem.top) d.lastShut).join
    (shut.single w0.stem endAt (mt ic.start.mp e))

theorem reassemble (left : Tack A s u) (right : Agrees A t v (nxt A t))
    (head : edge A v (tip A t) (φ A k (nxt A s))) (ic : Icon A u v (nxt A s) (φ A k (nxt A s)))
    (wu : Live A u) (wv : Live A v) (gate : Gate A k u)
    (table : raw A v=done A k (size A (raw A u)))
    (endAt : tip A v=φ A k (nxt A s)+width A k u v (nxt A s))
    (heat : hot A u (nxt A s) → RunHot A k u v (nxt A s))
    (idle : ¬hot A u (nxt A s) → ¬hot A v (φ A k (nxt A s))) :
    Reply A u k v := by
  refine ⟨assemble gate table (by rw [left.endAt];exact endAt) ?_,wu,wv,gate⟩
  intro i m
  rcases left.marked _ m with p|rfl
  · exact d.field left.early right wv.1.stem m (d.src.1.stem.below p)
  refine ⟨ic,fun _ => d.leg left right head wv.1 ic,fun a => (d.cap.not_gt a).elim,
    ?_,?_,fun _ => heat,fun _ => idle⟩
  · intro h
    rw [head.qeq,left.last.qeq];exact (d.root h.symm).2.2.1
  intro _
  rw [head.qeq,left.last.qeq,d.length left.early right wv.1.stem d.src.1.stem.top,d.tip_eq]

theorem arrived (left : Tack A s u) (right : Tack A t v)
    (ic : Icon A u v (nxt A s) (nxt A t))
    (wu : Live A u) (wv : Live A v) (gate : Gate A k u)
    (table : raw A v=done A k (size A (raw A u)))
    (cold : ¬hot A u (nxt A s)) (newCold : ¬hot A v (nxt A t)) :
    Reply A u k v := by
  have q := right.last
  rw [d.endLine] at q ic newCold
  exact d.reassemble left right.early q ic wu wv gate table
    (by rw [right.endAt,d.endLine,width_cold cold,add_zero]) (fun h => (cold h).elim) (fun _ => newCold)

theorem boundary : φ A k (P A k)≤nxt A t := by
  rw [d.endLine]
  rcases d.cap.eq_or_lt with eq|p
  · rw [eq]
  apply LE.le.trans _ ((d.old p).gate.disjoint le_rfl p).le
  exact le_self_add

theorem preserve_low (right : Agrees A t v (nxt A t)) (h : LowCopy A k s w t) :
    LowCopy A k u w v := fun _ l =>
  (h _ l).trans (right.before _ (l.trans_le d.boundary))

theorem finish (right : Agrees A t v (nxt A t)) (h : LowCopy A k s w t)
    (c : Supply A k u w) (z : Normalize A v) (r : Reply A u k v) : Step A u k w v :=
  ⟨z,r,c,d.preserve_low right h⟩

#print axioms reassemble
#print axioms finish
end Receipt

theorem Tack.receive (p : Tack A s t) (a : Live A s) (b : Live A t) (g : Gate A k t)
    (c : Supply A k t w) (u : Live A w)
    (prev : P A k<nxt A s → Gate A k s → Supply A k s w →
      ∃ v, Step A s k w v) :
    ∃ v, Receipt A s k v ∧ LowCopy A k s w v ∧ (v=w ∨ Step A s k w v) := by
  have l := b.1.stem.max _ g.cut
  rw [p.endAt] at l
  rcases l.eq_or_lt with eq|l
  · exact ⟨w,p.prior g a b.1 u eq.le (fun t => (t.ne eq).elim) (fun _ => c),
      fun _ _ => Identical.refl ..,.inl rfl⟩
  obtain ⟨e,f⟩ := p.query a.1 g c l
  obtain ⟨x,z⟩ := prev l e f
  exact ⟨x,p.prior g a b.1 z.reply.out l.le (fun _ => z.reply) (fun t => (l.ne t).elim),z.low,.inr z⟩

#print axioms Tack.receive

end
end GapStudy.ThreeSort.Local.Arith.Moves
