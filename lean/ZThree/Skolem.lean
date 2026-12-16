import ZThree.Clauses

/-! Simultaneous witness closure for each fixed formula in a
moving region. In particular the same hull can preserve the
finite generating clauses over every predecessor level named
inside it, regardless of the number of those levels.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a μ t : Obj D} {X : Type} {τ : Input D X}
    {σ : X → ℕ → Obj D} {F : X → Obj D → Prop}

def CorrectAt (a : Obj D) (τ : Input D X) (F : X → Obj D → Prop)
    (σ : X → ℕ → Obj D) (p : Clause) (t : Obj D) :=
  ∀ x, WithinSet t τ x → (Eval (Region a (F x)) (σ x) p ↔ Eval (Region t (F x)) (σ x) p)

theorem skolem (s : Setting W a μ) (b : Track W a τ)
    (u : Plain W (extra τ) (fun w => F w.1 w.2)) (l : Marked W τ σ) (p : Clause) :
    Demand W a μ (CorrectAt a τ F σ p) := by
  induction p generalizing X with
  | eq | mem | earlier => exact (Demand.trivial s).weaken fun _ _ _ _ _ _ => Iff.rfl
  | neg _ ih => exact (ih b u l).weaken fun _ _ _ h x e => not_congr (h _ e)
  | and _ _ ih jh =>
    exact ((ih b u l).and s (jh b u l)).weaken fun _ _ _ h _ e =>
      and_congr (h.1 _ e) (h.2 _ e)
  | ex i p ih =>
    let G := fun w : X × Obj D => F w.1
    let ρ := fun w : X × Obj D => update (σ w.1) i w.2
    let Q := fun x y => F x y ∧ Eval (Region a (F x)) (update (σ x) i y) p
    have c := ih (F:=G) (σ:=ρ) (b.up s) (guard_up u) (l.bind i)
    have w := b.reflect (P:=Q) s (u.and (eval_plain s.dom (F:=G) (guard_up u) p (l.bind i)))
    refine (c.and s w).weaken ?_
    rintro t _ m ⟨r,v⟩ x e
    rw [Eval,Eval]
    constructor
    · rintro ⟨y,⟨k,f⟩,q⟩
      obtain ⟨z,h,g,p⟩ := v _ e ⟨y,k,f,q⟩
      exact ⟨z,⟨h,g⟩,(r (x,z) (e.bind h)).mp p⟩
    rintro ⟨y,⟨h,g⟩,p⟩
    exact ⟨y,⟨m _ h,g⟩,(r (x,y) (e.bind h)).mpr p⟩

def ElementaryClause (a t : Obj D) (p : Clause) :=
  ∀ i x y z, mem i t → mem x t → mem y t → mem z t →
    (Eval (Region a (fun w => before w i)) (values z x y) p ↔
     Eval (Region t (fun w => before w i)) (values z x y) p)

theorem clause_demand (s : Setting W a μ) (p : Clause) :
    Demand W a μ (fun t => ElementaryClause a t p) := by
  let τ := extra (extra (TwoArgs D))
  let F := fun u : ((Obj D × Obj D) × Obj D) × Obj D => fun w => before w u.1.1.1
  let σ := fun u : ((Obj D × Obj D) × Obj D) × Obj D => values u.2 u.1.1.2 u.1.2
  have d : Track W a τ := ((Track.two s).up s).up s
  have u : Plain W (extra τ) (fun w => F w.1 w.2) :=
    Plain.before (Mark.snd W τ) (Mark.left W).fst.fst.fst
  have l : Marked W τ σ := by
    intro i
    unfold σ values
    split_ifs
    · exact Mark.snd _ _
    · exact (Mark.right W).fst.fst
    exact (Mark.snd W (TwoArgs D)).fst
  refine (skolem (F:=F) s d u l p).weaken ?_
  intro t _ _ q i x y z h k m n
  have b : WithinSet t (TwoArgs D) (i,x) := by
    rintro _ (rfl|rfl)
    · exact h
    exact k
  exact q _ ((b.bind m).bind n)

theorem menu_demand (s : Setting W a μ) :
    Demand W a μ (fun t => ∀ p ∈ D.ops, ElementaryClause a t p) :=
  Demand.all_list s (fun p t => ElementaryClause a t p) D.ops (fun p _ => clause_demand s p)

#print axioms skolem
#print axioms menu_demand
end GapStudy.ThreeSort.Local.Obj
