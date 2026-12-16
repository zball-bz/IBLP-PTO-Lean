import ZThree.ArithLow

/-! Literal initial diagrams, normal forms and the arithmetic
prefix lemma used for backwards propagation through deletion. -/
namespace GapStudy.ThreeSort.Local.Arith
open Function Encodable IBLP History OneY.PairPTO.ACA

theorem number_inj (A : World) : Injective (number A) := by
  intro i j h
  by_contra b
  have v : number A i≠number A j := by
    apply transfer (P:=fun A => number A i≠number A j)
    · arith_form
    simpa using b
  exact v h

theorem diagram_inj (A : World) : Injective (diagram A) :=
  fun _ _ e => encode_injective (number_inj A e)

theorem if_long (A : World) : ∀ x n, ¬ A.pred lessIndex n (size A x) →
    take A x n=normalize A x := by
  apply transfer (P:=fun A => ∀ x n, ¬A.pred lessIndex n (size A x) →
    take A x n=normalize A x)
  · arith_form
  intro x n
  change ¬ OneY.PairPTO.ACA.standard lessIndex n (size genuine x) → _
  rw [standard_less,size_std,take_std,norm_std]
  exact fun l => congrArg encode (List.take_of_length_le (Nat.le_of_not_gt l))

theorem prefix_step (A : World) : ∀ x i, take A x (A.raw.S i)=take A x i ∨
    A.pred stepIndex (take A x (A.raw.S i)) (take A x i) := by
  apply transfer (P:=fun A => ∀ x i, take A x (A.raw.S i)=take A x i ∨
    A.pred stepIndex (take A x (A.raw.S i)) (take A x i))
  · arith_form
  intro x i
  change take genuine x (i+1)=take genuine x i ∨ OneY.PairPTO.ACA.standard stepIndex
    (take genuine x (i+1)) (take genuine x i)
  rw [take_std,take_std,step_lit]
  by_cases l : i < (History.diagram x).length
  · have e := List.take_succ_eq_append_getElem l
    right
    rw [e]
    exact ⟨by intro h;simpa only [List.length_append,List.length_singleton,List.length_nil,Nat.succ_ne_zero] using congrArg List.length h,0,by rw [IBLP.zero,List.dropLast_concat]⟩
  left
  have e := Nat.le_of_not_gt l
  rw [List.take_of_length_le e,List.take_of_length_le (e.trans (Nat.le_succ _))]

theorem empty_no_step (A : World) (i : A.N) : ¬A.pred stepIndex (EmptyCode A) i :=
  fun h => ((step_read A _ _).mp h).2.1 rfl

theorem expand_step (A : World) (x : A.N) (h : Canonical A x) (k : x≠EmptyCode A) (i : A.N) :
    A.pred stepIndex x (act A x i) := (step_read _ _ _).mpr ⟨h,k,i,rfl⟩

theorem is_prefix (A : World) (X Y : Diagram) (h : X <+: Y) :
    Prefix A (diagram A X) (diagram A Y) := by
  apply transfer (P:=fun A => Prefix A (diagram A X) (diagram A Y))
  · arith_form
  simp only [Prefix,diagram_std,take_std,diagram_encode,size_std]
  exact congrArg _ (List.prefix_iff_eq_take.mp h).symm

#print axioms prefix_step
#print axioms is_prefix
end GapStudy.ThreeSort.Local.Arith
