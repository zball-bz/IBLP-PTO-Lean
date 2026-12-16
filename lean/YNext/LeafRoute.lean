import YNext.LeafGroup

namespace GapStudy.ThreeSort.Local.Arith.Moves.Siblings
open OneY.PairPTO.ACA
noncomputable section
variable {A : World} {s t u v w x y z i j k a p b r l n m : A.N} {d : ℕ}

theorem refs (v : Triple A s i) (d : ℕ) : Refs A s (rows d A s i) := by
  induction d with
  | zero =>
    exact Mentions.refs (three_read ..).1 (by
      intro j n l
      rcases (three_member ..).mp n with rfl|rfl|rfl
      · exact v.edge.left
      · exact v.edge.right
      exact (lt_irrefl _ l).elim)
  | succ d ih =>
    intro j b e p c l
    rw [rows_next,append_size] at e
    rw [rows_next] at c
    rcases e.lt_or_eq with w|rfl
    · have h := lt_succ.mp w
      have a : 0<j := ((zero_bound _ _).trans_lt (lt_succ.mpr le_rfl)).trans_le b
      rw [append_early _ _ _ _ a h] at c
      exact ih j b h p c l
    rw [append_read,control,(leaf_read ..).1] at c
    rcases (leaf_member ..).mp c with rfl|rfl|rfl|rfl
    · exact v.edge.left
    · exact v.edge.right
    · exact (lt_irrefl _ l).elim
    exact (l.not_ge ((inside A s i d).trans (add_right_more _ _ _))).elim

theorem written (v : Live A s) (i : A.N) (d : ℕ) :
    Written A s (rows d A s i) 0 0 0 0 (cluster d A s i) :=
  put_correct v.1.stem (sub v d) (inside A s i d) _ _ _ _

theorem tack (q : Triple A s i) (d : ℕ) : Tack A s (cluster d A s i) :=
  (written q.live i d).tack q.live.1.stem (sub q.live d)
    (by rw [first];exact (three_read ..).2.2.2.1)

theorem silent (p : Plant d A s i) : Silent A s (cluster d A s i) := by
  have w := p.1
  have z := written w.live i d
  have t := tack w d
  have y := fun e => z.hot.mp e rfl
  refine ⟨w.live,⟨?_,t.covers w.live (z.rows.symm ▸ refs w d),z.rows.symm ▸ p.2⟩,z.norm,t,y⟩
  exact t.route w.live.1 (by rw [z.rows];exact inside A s i d) (.inl z.slot)
    (fun _ => z.slot) (fun h => (w.cold h).elim) (fun h => (y h).elim)

theorem control_low (d : ℕ) (A : World) (s i : A.N) :
    Literal A (control d A s i) ∧ pivot A (control d A s i)=tip A s ∧
      minPt A (control d A s i)=i ∧ father A (control d A s i)=nxt A s ∧
      CanSend A (control d A s i) i := leaf_read ..

theorem control_last (q : Triple A s i) (d : ℕ) :
    mate A (cluster d A s i) (control d A s i) i=nxt A s :=
  mate_leaf A _ _ _ _ _ q.edge.lt

theorem added_cold (q : Triple A s i) (d : ℕ) :
    ¬hot A (cluster d A s i) (tip A (cluster d A s i)) := by
  have w := written q.live i d
  rw [w.endAt]
  exact fun h => w.hot.mp h rfl

#print axioms refs
#print axioms silent
end
end GapStudy.ThreeSort.Local.Arith.Moves.Siblings
