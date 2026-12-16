import ZThree.ClosureDemand

/-! Success-only Skolem functions. Taking the first witness to a
universal level-r test is existential at level r+1. The bounded
search for a smaller witness uses the preceding rules and their
dual; failures never require an axiom of class choice.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {r : ℕ} {R : Obj D → Obj D → Prop}

def AllWitnesses (W : Scope D) (R : Obj D → Obj D → Prop) (t : Obj D) :=
  ∀ x, mem x t → (∃ y, W.has y ∧ R x y) → ∃ y, mem y t ∧ R x y

theorem skolem_op (s : Schemas W (r+1))
    (d : Grade W true r (TwoArgs D) (fun w => R w.1 w.2)) :
    PartialMap W (r+1) (Select R) := by
  have l := s.rules r (by omega)
  have k := s.rules (r+1) le_rfl
  have v : Grade W false r (TwoArgs D)
      (fun w => ∀ i, before i w.2 → ¬R w.1 i) := by
    refine l.forallPart true (Mark.right W) ?_
    intro Y υ π m i t
    exact (d.comp (Subst.two (m.pull (Mark.left _)) t)).neg
  exact ⟨k.both (d.shift false) v.raise,fun _ _ _ _ _ _ x y => First.unique x y⟩

theorem Require.witness (K : Space D) (s : Schemas W (r+1))
    (d : Grade W true r (TwoArgs D) (fun w => R w.1 w.2)) :
    Require W K (r+1) (AllWitnesses W R) := by
  refine ⟨_,skolem_op s d,?_⟩
  intro t h g x m p
  have v := Scope.down h.has m
  have q : Grade W true r (OneArg D) (R x) :=
    d.comp (Subst.two (Mark.const v) (Mark.id W))
  obtain ⟨y,u,k⟩ := grade_first_in (s.rules _ (by omega)) q p
  exact ⟨y,g _ m _ u k,k.1⟩

theorem Require.bounded (K : Space D) (s : Schemas W (r+1))
    (d : LocalRelation W R) : Require W K (r+1) (AllWitnesses W R) :=
  Require.witness K s ((d (Mark.left W) (Mark.right W)).grade _ _)

theorem Require.trivial (W : Scope D) (K : Space D) (r : ℕ) :
    Require W K r (fun _ => True) :=
  ⟨Eq,⟨(Plain.eq (Mark.left W) (Mark.right W)).grade _ _,
    fun _ _ _ _ _ _ a b => a.symm.trans b⟩,fun _ _ _ => True.intro⟩

theorem Require.for_list {I : Type} (s : Working W (r+1) (ordinal K))
    (P : I → Obj D → Prop) (l : List I)
    (h : ∀ i ∈ l, Require W K (r+1) (P i)) :
    Require W K (r+1) (fun t => ∀ i ∈ l, P i t) := by
  induction l with
  | nil => exact (trivial W K _).weaken fun _ _ _ _ x => by cases x
  | cons x xs ih =>
    have q := ih fun i m => h i (List.mem_cons_of_mem _ m)
    refine ((h x (.head _)).and s q).weaken ?_
    rintro t _ ⟨p,w⟩ i e
    rcases List.mem_cons.mp e with rfl|m
    · exact p
    exact w _ m

#print axioms skolem_op
#print axioms Require.witness
end GapStudy.ThreeSort.Local.Obj
