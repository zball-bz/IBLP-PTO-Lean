import YNext.LeafPlain

namespace GapStudy.ThreeSort.Local.Arith.Moves.Siblings
open OneY.PairPTO.ACA
noncomputable section
variable {A : World} {s t u v w x y z i j k a p b r l n m : A.N} {d : ℕ}

/-! Physical list attached at an existing blue endpoint. Only the
long row is visible. The remaining d siblings stay in the diagram. -/
def rows : ℕ→(A : World)→A.N→A.N→A.N
  | 0, A, s, i => append A (raw A s) (threeRow A s i)
  | d+1, A, s, i =>
      let v := rows d A s i
      append A v (leaf A i (tip A s) (nxt A s) (size A v+1))

def cluster (d : ℕ) (A : World) (s i : A.N) := put A s (rows d A s i) 0 0 0 0

def control (d : ℕ) (A : World) (s i : A.N) :=
  leaf A i (tip A s) (nxt A s) (size A (rows d A s i)+1)

def Plant (d : ℕ) (A : World) (s i : A.N) :=
  Triple A s i ∧ Reach A (rows d A s i)

theorem rows_def (d : ℕ) : DefBinary (rows d) := by
  induction d with
  | zero =>
    intro Γ s i h b
    simp only [rows]
    route_form
  | succ d ih =>
    intro Γ s i h b
    have q := ih h b
    exact append_def q (leaf_def b (tip_def h) (nxt_def h) (add_def (size_def q) one_def))

theorem cluster_def (d : ℕ) : DefBinary (cluster d) := by
  intro Γ s i h b
  unfold cluster
  route_form

theorem control_def (d : ℕ) : DefBinary (control d) := by
  intro Γ s i h b
  unfold control
  route_form

theorem Plant_def (d : ℕ) {Γ : Context} {s i : Value Γ} (h : Term Γ s) (b : Term Γ i) :
    Def Γ (fun A v => Plant d A (s A v) (i A v)) := by
  unfold Plant
  route_form

@[simp] theorem rows_next (A : World) (s i : A.N) (d : ℕ) :
    rows (d+1) A s i=append A (rows d A s i) (control d A s i) := rfl

theorem append_canon (A : World) : ∀ s i, normalize A (append A s i)=append A s i := by
  apply Arith.transfer (P:=fun A => ∀ s i, normalize A (append A s i)=append A s i)
  · route_form
  intro s i
  rw [append_std,norm_std,History.diagram_encode]

theorem rows_canon (A : World) (s i : A.N) (d : ℕ) :
    normalize A (rows d A s i)=rows d A s i := by
  cases d <;> exact append_canon .. 

theorem earlier (A : World) (s i : A.N) (d : ℕ) :
    initial A (rows d A s i) (rows (d+1) A s i) :=
  initial_append _ _ _ (rows_canon ..)

theorem sub (v : Live A s) (d : ℕ) : initial A (raw A s) (rows d A s i) := by
  induction d with
  | zero => exact initial_append _ _ _ v.2.2.canonical
  | succ d ih => exact initial_trans _ _ _ _ ih (earlier ..)

theorem Plant.previous (q : Plant (d+1) A s i) : Plant d A s i :=
  ⟨q.1,(earlier A s i d : take A (rows (d+1) A s i) (size A (rows d A s i))=_) ▸
    reach_take _ _ _ q.2⟩

theorem inside (A : World) (s i : A.N) (d : ℕ) : nxt A s≤size A (rows d A s i) := by
  induction d with
  | zero => exact (append_size ..).ge
  | succ d ih =>
    rw [rows_next,append_size]
    exact ih.trans (add_right_more _ _ _)

theorem first (A : World) (s i : A.N) (d : ℕ) :
    row A (rows d A s i) (nxt A s)=threeRow A s i := by
  induction d with
  | zero =>
    change row A (append A (raw A s) (threeRow A s i)) (size A (raw A s)+1)=_
    rw [append_read,(three_read ..).1]
  | succ d ih =>
    rw [rows_next,append_early A _ _ _ ((zero_bound _ _).trans_lt (lt_succ.mpr le_rfl))
      (inside A s i d),ih]

#print axioms first
#print axioms Plant.previous
end
end GapStudy.ThreeSort.Local.Arith.Moves.Siblings
