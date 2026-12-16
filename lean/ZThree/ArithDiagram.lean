import ZThree.ArithMacros

/-! A numerical interpretation of the actual diagram functions,
including the exceptional expansion at zero and at one. The
definitions are total even on malformed codes. -/
namespace GapStudy.ThreeSort.Local.Arith
open Function OneY.PairPTO.ACA Encodable IBLP History

noncomputable section
abbrev number (A : World) (n : ℕ) := OmegaY.PTO.Sentence.num A.raw n
abbrev diagram (A : World) (X : Diagram) := number A (encode X)

theorem canonical_pr : Primrec (fun x => encode (History.diagram x)) :=
  Primrec.encode.comp diagram_pr
theorem operation_pr : Primrec₂ (fun x n => encode (op (History.diagram x) n)) :=
  Primrec₂.mk (Primrec.encode.comp (History.PR.op_pr.comp (diagram_pr.comp Primrec.fst) Primrec.snd))
theorem prefix_pr : Primrec₂ (fun x n => encode ((History.diagram x).take n)) :=
  Primrec₂.mk (Primrec.encode.comp
    (Primrec.list_take.comp Primrec.snd (diagram_pr.comp Primrec.fst)))
theorem drop_pr : Primrec (fun x => encode (History.diagram x).dropLast) :=
  Primrec.encode.comp (History.PR.init.comp diagram_pr)
theorem size_pr : Primrec (fun x => (History.diagram x).length) :=
  Primrec.list_length.comp diagram_pr

abbrev normalize : Arrow := lift canonical_pr.to_comp
abbrev act : Binary := lift₂ operation_pr.to_comp
abbrev take : Binary := lift₂ prefix_pr.to_comp
abbrev drop : Arrow := lift drop_pr.to_comp
abbrev size : Arrow := lift size_pr.to_comp

abbrev Canonical (A : World) (x : A.N) := normalize A x=x
abbrev EmptyCode (A : World) := diagram A []
abbrev Prefix (A : World) (x y : A.N) := take A y (size A x)=x

@[simp] theorem number_std (n : ℕ) : number genuine n=n :=
  OmegaY.PTO.Sentence.num_nat n
@[simp] theorem diagram_std (X : Diagram) : diagram genuine X = encode X := number_std _
@[simp] theorem act_std (x n : ℕ) : act genuine x n = encode (op (History.diagram x) n) :=
  eval_lift₂ _ _ _
@[simp] theorem norm_std (x : ℕ) : normalize genuine x=encode (History.diagram x) :=
  eval_lift _ _
@[simp] theorem take_std (x n : ℕ) : take genuine x n=encode ((History.diagram x).take n) :=
  eval_lift₂ _ _ _
@[simp] theorem drop_std (x : ℕ) : drop genuine x=encode (History.diagram x).dropLast :=
  eval_lift _ _
@[simp] theorem size_std (x : ℕ) : size genuine x=(History.diagram x).length :=
  eval_lift _ _

theorem step_read (A : World) : ∀ x y, A.pred stepIndex x y ↔
    Canonical A x ∧ x≠EmptyCode A ∧ ∃ i, act A x i=y := by
  apply transfer (P:=fun A => ∀ x y, A.pred stepIndex x y ↔
    Canonical A x ∧ x≠EmptyCode A ∧ ∃ i, act A x i=y)
  · arith_form
  intro x y
  change OneY.PairPTO.ACA.standard stepIndex x y ↔ _
  rw [standard_step]
  simp only [step,witness,Canonical,norm_std,EmptyCode,diagram_std,act_std]
  constructor
  · rintro ⟨i,m,h,e⟩
    exact ⟨m,fun q => h (by rw [q,diagram_encode]),i,e⟩
  rintro ⟨m,h,i,e⟩
  exact ⟨i,m,fun q => h (m.symm.trans (congrArg encode q)),e⟩

theorem diagram_actual (A : World) (X : Diagram) : Canonical A (diagram A X) := by
  apply transfer (P:=fun A => Canonical A (diagram A X))
  · arith_form
  simp [Canonical]

theorem act_literal (A : World) (X : Diagram) (i : ℕ) :
    act A (diagram A X) (number A i)=diagram A (op X i) := by
  apply transfer (P:=fun A => act A (diagram A X) (number A i)=diagram A (op X i))
  · arith_form
  simp

theorem act_domain (A : World) : ∀ x n, Canonical A (act A x n) := by
  apply transfer (P:=fun A => ∀ x n, Canonical A (act A x n))
  · arith_form
  simp [Canonical]

theorem take_domain (A : World) : ∀ x n, Canonical A (take A x n) := by
  apply transfer (P:=fun A => ∀ x n, Canonical A (take A x n))
  · arith_form
  simp [Canonical]

theorem drop_eq (A : World) : ∀ x, act A x A.raw.zero=drop A x := by
  apply transfer (P:=fun A => ∀ x, act A x A.raw.zero=drop A x)
  · arith_form
  intro x
  change act genuine x 0=_
  rw [act_std,drop_std,IBLP.zero]

end
#print axioms step_read
#print axioms act_literal
end GapStudy.ThreeSort.Local.Arith
