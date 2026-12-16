import ZThree.GoodPrefix

/-! Additional first-order closure requirements on a countable
hull. These are useful for fixed finite operations, such as
evaluation and inspection of a function graph. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A B : Space D} {t μ a : Obj D} {f j : Obj D → Obj D}

def Static (a : Obj D) (p : Clause) (t : Obj D) :=
  ∀ x y z, mem x t → mem y t → mem z t →
    (Eval (fun w => mem w a) (values x y z) p ↔ Eval (fun w => mem w t) (values x y z) p)

theorem static_demand (s : Setting W a μ) (p : Clause) : Demand W a μ (Static a p) := by
  let τ := extra (TwoArgs D)
  let σ := fun w : (Obj D × Obj D) × Obj D => values w.1.1 w.1.2 w.2
  have h : Marked W τ σ := by
    intro i
    dsimp only [σ,values]
    split_ifs
    · exact (Mark.left _).fst
    · exact (Mark.right _).fst
    exact Mark.snd _ _
  have u : Plain W (extra τ) (fun _ => True) :=
    (Plain.eq (Mark.snd W τ) (Mark.snd W τ)).congr fun _ => by simp
  have d := skolem (F:=fun _ _ => True) s ((Track.two s).up s) u h p
  refine d.weaken ?_
  intro t _ _ l x y z i j k
  have e := l _ ((in_two i j).bind k)
  have eq (a : Obj D) : Region a (fun _ => True) = fun x => mem x a :=
    funext fun _ => propext (and_iff_left trivial)
  rw [eq,eq] at e
  exact e

theorem Lift.clause (C : Condensed W A B t f) (J : Lift W B t f j)
    {p : Clause} (s : Static (level A) p t) {x y z : Obj D}
    (h : Inside B x) (k : Inside B y) (l : Inside B z) :
    On A (values (j x) (j y) (j z)) p ↔ On B (values x y z) p := by
  have u := J.into x h
  have v := J.into y k
  have w := J.into z l
  have d := s _ _ _ u v w
  have a : (fun i => mem i (level A))=Inside A := funext fun _ => propext (mem_level _ _)
  have e : (fun i => mem i t)=HereAt t A :=
    funext fun _ => propext (and_iff_left_of_imp C.inside).symm
  rw [a,eval_on,e] at d
  have g (i) : HereAt t A (values (j x) (j y) (j z) i) := by
    unfold values
    split_ifs
    · exact ⟨u,C.inside u⟩
    · exact ⟨v,C.inside v⟩
    exact ⟨w,C.inside w⟩
  refine d.trans ((C.lift_eval C.iso _ g p).trans ?_)
  have o : f ∘ values (j x) (j y) (j z)=values x y z := by
    funext i
    simp [values,apply_ite f,J.cancel _ h,J.cancel _ k,J.cancel _ l]
  rw [o]

#print axioms Lift.clause
end GapStudy.ThreeSort.Local.Obj
