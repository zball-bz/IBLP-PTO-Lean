import YNext.LeafRoute

namespace GapStudy.ThreeSort.Local.Arith.Moves.Siblings
open OneY.PairPTO.ACA
noncomputable section
variable {A : World} {s t u v w x y z i j k a p b r l n m : A.N} {d : ℕ}

/-! A trial at the visible long row or to its left leaves the
entire sibling tail in consecutive positions, including the pivot
and the long row referred to by every fourth-entry control. -/

theorem at_old (_v : Verified A k) (sub : initial A x (drop A (X A k)))
    (p : 0<j) (l : j≤size A x) : row A (X A k) j=row A x j :=
  ((initial_facts _ _ _ (initial_trans _ _ _ _ sub (drop_initial _ _))).2.2 j p l).symm

theorem copied (q : Triple A s i) (v : Receipt A s k t) (d : ℕ)
    (sub : initial A (rows d A s i) (drop A (X A k))) :
    done A k (size A (rows d A s i))=rows d A t (φ A k i) := by
  have z := v.verified
  have h : 0<nxt A s := (zero_bound _ _).trans_lt (lt_succ.mpr le_rfl)
  induction d with
  | zero =>
    have l := before_control _ _ _ z sub
    have y := (at_old z sub h (inside A s i 0)).trans (first A s i 0)
    have m : size A (rows 0 A s i)=nxt A s := append_size _ _ _
    rw [m] at l ⊢
    have a := plain_three A k (nxt A s) i (tip A s) z v.cap l y
    rw [←v.rows,←v.endLine,←v.cold q.cold] at a
    exact a
  | succ d ih =>
    have w := ih (initial_trans _ _ _ _ (earlier A s i d) sub)
    have l := before_control _ _ _ z sub
    let N := size A (rows d A s i)+1
    have a : size A (rows (d+1) A s i)=N := append_size _ _ _
    have b := v.cap.trans (inside A s i d)
    have u : P A k≤N := b.trans (add_right_more _ _ _)
    have p := (front_physical _ _ _ z b).2.2.1.trans w
    have y : row A (X A k) N=control d A s i := by
      rw [at_old z sub (v.pos.trans_le u) a.ge,rows_next]
      exact (append_read ..).trans (control_low ..).1
    have f : father A (row A (front A k N) (φ A k (nxt A s)))=φ A k (tip A s) := by
      rw [p,←v.endLine,first,←v.cold q.cold]
      exact (three_read ..).2.2.2.1
    have r := plain_leaf A k N i (tip A s) (nxt A s) z u (a.ge.trans_lt l) y f
    have j := (front_physical _ _ _ z u).1
    rw [a,r,←j,p,←v.endLine,←v.cold q.cold]
    rfl

theorem received (q : Plant d A s i) (g : Gate A k (cluster d A s i))
    (v : Receipt A s k t) (b : Blue A s k t) : Plant d A t (φ A k i) := by
  have w := written q.1.live i d
  have h := g.sub
  rw [w.rows] at h
  have u := copied q.1 v d h
  have z : Reach A (rows d A t (φ A k i)) :=
    u ▸ v.verified.done (v.cap.trans (inside A s i d)) (before_control _ _ _ v.verified h)
  have p := q.1
  have f := b _ p.edge.right ((zero_bound _ _).trans_lt p.edge.lt)
    (p.slot.trans_ne (pos_one A).ne')
  refine ⟨⟨v.out,?_,mt v.tipHot.mp p.cold,?_,?_⟩,z⟩
  · rw [v.cold p.cold];exact (v.icon p.edge.right).slot.trans p.slot
  · rw [v.cold p.cold];exact v.single p.edge f
  have a (d : ℕ) : Reach A (rows d A t (φ A k i)) → Reach A (rows 0 A t (φ A k i)) := by
    induction d with
    | zero => exact id
    | succ d ih =>
      intro w
      exact ih ((earlier A t (φ A k i) d : take A _ _=_) ▸ reach_take _ _ _ w)
  exact a d z

theorem cluster_step (p : Plant d A s i) (g : Gate A k (cluster d A s i))
    (v : Receipt A s k t) (b : Blue A s k t)
    (z : Supply A k (cluster d A s i) u) (l : LowCopy A k s u t) :
    Step A (cluster d A s i) k u (cluster d A t (φ A k i)) := by
  have h := received p g v b
  have y := g.sub
  rw [(written p.1.live i d).rows] at y
  exact copied_silent (silent p) (silent h) (written p.1.live _ _) (written h.1.live _ _)
    v g z l (copied p.1 v d y)

#print axioms copied
#print axioms received
#print axioms cluster_step
end
end GapStudy.ThreeSort.Local.Arith.Moves.Siblings
