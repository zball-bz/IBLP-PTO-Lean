import PanelRoot.Anchor

/-! Move a fixed external finite derivation to an arbitrary number
world. Only the numerical clauses of each individual step are
transferred. The derivation itself is not reified in the model. -/
namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

private abbrev openIndex (A : World) (j : ℕ) := number A j + 1

theorem Build.transport (A : World) {r h : ℕ} {a s : genuine.N}
    (d : Build genuine r h a s) : Build A r h (number A a) (number A s) := by
  induction d with
  | first =>
    have m : number A (tip genuine (platform genuine))=tip A (platform A) ∧
        number A (highStart genuine)=highStart A := by
      apply Arith.transfer (P:=fun A =>
        number A (tip genuine (platform genuine))=tip A (platform A) ∧
        number A (highStart genuine)=highStart A)
      · unfold highStart platform initialTwo initialOne
        route_form
      simp only [number_std,and_self]
    rw [m.1,m.2]
    exact .first
  | @long h a s b _ cost p l ih =>
    have m : Triple A (number A s) (number A b) ∧ number A a ≤ number A b ∧
        number A (tripled genuine s b)=tripled A (number A s) (number A b) := by
      apply Arith.transfer (P:=fun A => Triple A (number A s) (number A b) ∧ number A a ≤ number A b ∧
        number A (tripled genuine s b)=tripled A (number A s) (number A b))
      · route_form
      simp only [number_std]
      exact ⟨p,l,trivial⟩
    rw [m.2.2]
    exact .long ih cost m.1 m.2.1
  | @«seal» h a s u x _ j cost p ih =>
    have m : BSeat A (number A s) (number A a) (number A u) (number A j) (number A x) ∧
        number A (sealedAt genuine s x)=sealedAt A (number A s) (number A x) := by
      apply Arith.transfer (P:=fun A =>
        BSeat A (number A s) (number A a) (number A u) (number A j) (number A x) ∧
        number A (sealedAt genuine s x)=sealedAt A (number A s) (number A x))
      · route_form
      simp only [number_std] at p ⊢
      exact ⟨p,trivial⟩
    rw [m.2]
    exact .seal ih j cost m.1
  | @openRows h a s x _ j cost p ih =>
    have m : OpenRows A (number A s) (number A a) (number A j) (number A x) ∧
        number A (tip genuine s)=tip A (number A s) ∧
        number A (opening genuine s x (openIndex genuine j))=
          opening A (number A s) (number A x) (openIndex A j) := by
      apply Arith.transfer (P:=fun A =>
        OpenRows A (number A s) (number A a) (number A j) (number A x) ∧
        number A (tip genuine s)=tip A (number A s) ∧
        number A (opening genuine s x (openIndex genuine j))=
          opening A (number A s) (number A x) (openIndex A j))
      · unfold openIndex;route_form
      simp only [number_std] at p ⊢
      exact ⟨p,trivial,trivial⟩
    erw [m.2.1,m.2.2]
    exact .openRows ih j cost m.1

theorem transport_prefix (A : World) {s : genuine.N} {X : IBLP.Diagram}
    (h : X <+: History.diagram (raw genuine s)) :
    initial A (Arith.diagram A X) (raw A (number A s)) := by
  apply Arith.transfer (P:=fun A => initial A (Arith.diagram A X) (raw A (number A s)))
  · unfold Arith.diagram
    route_form
  rw [number_std,diagram_std,initial,take_std,size_std,History.diagram_encode,
    ←List.prefix_iff_eq_take.mp h]

theorem transport_family
    (root : ∀ j u : ℕ, ∃ h a s, Build genuine (j+1) h a s ∧
      IBLP.op (IBLP.op IBLP.D (j+2)) u <+: History.diagram (raw genuine s))
    (A : World) (j u : ℕ) :
    ∃ h a s, Build A (j+1) h a s ∧
      initial A (Arith.diagram A (IBLP.op (IBLP.op IBLP.D (j+2)) u)) (raw A s) := by
  obtain ⟨h,a,s,e,l⟩ := root j u
  exact ⟨h,_,_,e.transport A,transport_prefix A l⟩

#print axioms Build.transport
#print axioms transport_family
end
end GapStudy.ThreeSort.Local.Arith.Moves
