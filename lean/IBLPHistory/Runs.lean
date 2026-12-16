import IBLPHistory.Dispatch
import OneYTruth.OmegaPTO.FormulaCode
import OneYTruth.Gap.SetTreeDef

/-! Expansions of internally coded diagrams in a three-sorted model.
An external function on a nonstandard number sort is admitted as a
path only if an actual real of the model codes its whole graph. -/
namespace GapStudy.History
open IBLP Encodable
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open ThreeSort ThreeSort.Arithmetic
open OmegaY.PTO.Gap
variable {M : ThreeSort.Model} {W : ℕ → M.N → M.N → Prop}

def TrueArithmetic (M : ThreeSort.Model) :=
  ∀ p, numberTruth p → Valid M.pred (Arithmetic.Reals M) p

def Run (M : ThreeSort.Model) (A : Raw M.pred) (z : M.N) :=
  ∃ (f : M.N → M.N) (u : M.R),
    (∀ i x, M.lower (A.pair i x) u ↔ f i = x) ∧ f A.zero = z ∧
    ∀ i, M.pred stepIndex (f i) (f (A.S i))

def Terminates (M : ThreeSort.Model) (A : Raw M.pred) (X : Diagram) :=
  ¬Run M A (OmegaY.PTO.Sentence.num A (encode X))

def startSymbol (X : Diagram) := Raw.runIndex (.const (encode X))
noncomputable def terminateAx (X : Diagram) := noLiveSet (startSymbol X) stepIndex

theorem symbol (X : Diagram) : standard (startSymbol X) = initial X := by
  rw [startSymbol,OmegaY.PTO.Sentence.graph_const Raw.standardModel,OmegaY.PTO.Sentence.num_nat]
  rfl

theorem truth_model (m : Numeric M) (t : TrueArithmetic M) :
    ModelOf numberTruth M.pred (Arithmetic.Reals M) := by
  refine ⟨m.existsSet,?_⟩
  intro p h
  cases h with
  | number a => exact t _ a
  | induction => exact m.base _ .induction
  | comp a b => exact m.base _ (.comp a b)

theorem raw_agree {N : Type} {W : ℕ → N → N → Prop} (A B : Raw W) :
    A.zero=B.zero ∧ A.S=B.S ∧ A.pair=B.pair := by
  have z := (B.zero_graph A.zero A.zero).mp ((A.zero_graph _ _).mpr rfl)
  have s : A.S = B.S := funext fun x =>
    (B.succ_graph _ _).mp ((A.succ_graph x _).mpr rfl)
  refine ⟨z,s,?_⟩
  funext x y
  have i := (B.fst_graph _ _).mp ((A.fst_graph _ x).mpr (A.left_pair x y).symm)
  have j := (B.snd_graph _ _).mp ((A.snd_graph _ y).mpr (A.right_pair x y).symm)
  exact (B.pair_unpair _).symm.trans (congrArg₂ B.pair i.symm j.symm)

theorem of_no_run (A : SetTree.Arithmetic M.pred (Arithmetic.Reals M)) (X : Diagram)
    (h : Terminates M A.raw X) :
    Valid M.pred (Arithmetic.Reals M) (terminateAx X) := by
  letI := M.num
  obtain ⟨U,d⟩ := A.model.existsSet
  apply (valid_noLiveSet d _ _).mpr
  rintro ⟨P,p,⟨n,x,init,e⟩,live⟩
  rw [startSymbol,OmegaY.PTO.Sentence.graph_const A.raw] at init
  obtain ⟨ord,z,B,sets⟩ := RawModel.of_raw A.raw A.linear A.zero A.succ A.pred
    (A.model.ti_with p)
  have ad : Geo.Ad B.M P := by rw [Geo.Ad,sets]; exact Definable.predicate _ _
  obtain ⟨f,hf,l,_,t⟩ := B.M.orbit ad (B.relation stepIndex) live e
  let q := fun i => f (B.M.left i) = B.M.right i
  have good : Geo.Ad B.M q := (hf.comp B.M.left_fn).eq B.M.right_fn
  rw [Geo.Ad,sets] at good
  obtain ⟨u,b⟩ := A.model.closed p good
  obtain ⟨e₀,e₁,e₂⟩ := raw_agree A.raw B.toRaw
  apply h
  refine ⟨f,u,?_,?_,?_⟩
  · intro i y
    change setOfReal M u (A.raw.pair i y) ↔ _
    rw [b,e₂,B.p]
    simp only [q,B.M.fst,B.M.snd]
  · rw [e₀,B.z,l]
    exact init.symm
  · rw [e₁,B.s]
    exact t

theorem no_run_of_valid (A : SetTree.Arithmetic M.pred (Arithmetic.Reals M)) (X : Diagram)
    (h : Valid M.pred (Arithmetic.Reals M) (terminateAx X)) :
    Terminates M A.raw X := by
  letI := M.num
  rintro ⟨f,u,p,l,t⟩
  let W := M.pred
  have q : Arithmetic.Reals M (setOfReal M u) := ⟨u,rfl⟩
  obtain ⟨ord,z,B,sets⟩ := RawModel.of_raw A.raw A.linear A.zero A.succ A.pred (A.model.ti_with q)
  obtain ⟨e₀,e₁,e₂⟩ := raw_agree A.raw B.toRaw
  have adm : Geo.Ad B.M (setOfReal M u) := by
    rw [Geo.Ad,sets];exact Definable.predicate _ _
  have ran : Geo.Ad B.M (fun y => ∃ i, f i = y) := by
    apply B.M.ex (p:=fun y i => f i=y)
    intro y i hy hi
    apply (adm.subst (hi.pair hy)).of_eq
    intro j
    rw [← B.p,←e₂]
    exact p _ _
  rw [Geo.Ad,sets] at ran
  apply (valid_noLiveSet q _ _).mp h
  refine ⟨_,A.model.closed q ran,⟨A.raw.zero,_,?_,A.raw.zero,rfl⟩,?_⟩
  · rw [startSymbol,OmegaY.PTO.Sentence.graph_const A.raw]
    exact l.symm
  rintro x ⟨i,rfl⟩
  exact ⟨_,t i,_,rfl⟩

theorem term_iff (A : SetTree.Arithmetic M.pred (Arithmetic.Reals M)) (X : Diagram) :
    Terminates M A.raw X ↔ Valid M.pred (Arithmetic.Reals M) (terminateAx X) :=
  ⟨of_no_run A X,no_run_of_valid A X⟩

#print axioms symbol
#print axioms truth_model
#print axioms term_iff
end GapStudy.History
