import GapBridge.FiniteWindow
import GapBridge.FirstHit

/-!
# A second bound for the one-coordinate interpretation

Keep the upstream language, comprehension, bounding, arithmetic,
ordinary induction and recursion clauses. Omit only induction on the
external clock sort. In this case the three families of static prices
fit in a single band. The ranking cut is supplied by FirstHit.
The availability and initialization arguments are adapted from
OneYTruth/Gap/{AuxTheory,CompCompiler}.lean, Phyrion1343/WO-PTO-Lean,
e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Comp.Compact.Reduced
open Aux OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Ordinal
variable {K r m D : ℕ} {X : Type} [LinearOrder X]

inductive LawSet (S : Signature K r m) : F K r m → Prop where
  | law {p} : Law p → LawSet S p
  | arithmetic {p} : numberTruth p → LawSet S (F.numbers p)
  | natInd : LawSet S (F.numbers (inductionOn lessIndex))
  | comprehension (x y : ℕ) (p : F K r m) : ¬p.free .set y → LawSet S (F.compre x y p)
  | bounded (n x y : ℕ) (p : F K r m) : x≠y → ¬p.free .ord y → LawSet S (F.bound n x y p)
  | recurs (i : Fin r) : LawSet S (F.recursion i (S.body i))

def base (S : Signature K r m) : Aux.Theory K r m := {p | LawSet S p}

theorem included (S : Signature K r m) : base S ⊆ Aux.theory S := by
  intro p h
  change LawSet S p at h
  cases h with
  | law h => exact Aux.Axiom.law h
  | arithmetic h => exact Aux.Axiom.arithmetic h
  | natInd => exact Aux.Axiom.natInd
  | comprehension i j p h => exact Aux.Axiom.comprehension i j p h
  | bounded n i j p ne free => exact Aux.Axiom.bounded n i j p ne free
  | recurs i => exact Aux.Axiom.recurs i

theorem available (T : Setup K r m D X) [WellFoundedLT X] (p : F K r m) (h : p ∈ base T.sig) :
    T.data.supplies p := by
  change LawSet T.sig p at h
  cases h with
  | law h => exact Setup.laws T.numeric T.lawOps h
  | arithmetic h => exact T.numeric.arithmetic h
  | natInd => exact Numeric.natInd (N:=T.numeric)
  | comprehension i j p h => exact T.comprehension i j p h
  | bounded n i j p ne free => exact T.bounded n i j p ne free
  | recurs i => exact T.recursion i

theorem estimate (pos : 0<r) (S : Signature K r m) (Q : Presentation)
    (d : Aux.Refute (base S) (Aux.target Q)) [WellFoundedLT X]
    (W : OpenBands (K+1) (r+1) X) :
    Q.otp ≤ Ordinal.type ((· < ·) : X → X → Prop) := by
  letI := Q.wo
  let Z := Core.saturate W
  obtain ⟨A⟩ := locations Z pos
  let D := max 20 (Finset.univ.sup fun i => (S.body i).shape.depth)
  have depth (i) : (S.body i).shape.depth ≤ D :=
    le_trans (Finset.le_sup (f:=fun i => (S.body i).shape.depth) (Finset.mem_univ i))
      (le_max_right _ _)
  let T : Setup K r m D X := ⟨r,le_rfl,Z,Core.saturated W,A,pos,S,depth,le_max_left _ _,Q.lt⟩
  exact (machine Q.lt Z.E (T.kickoff Q rfl (available T) d)).bound

theorem pair_bound (pos : 0<r) (S : Signature 0 r m) (Q : Presentation)
    (d : Aux.Refute (base S) (Aux.target Q)) : Q.otp ≤ kappa (r+1) := by
  let L := @Sparse.lt (r+1)
  letI := IsWellOrder.linearOrder L
  letI : WellFoundedLT (Sparse.Point (r+1)) := ⟨(sparseOrder _).wf⟩
  let P : Pair (r+1) ((· < ·) : Sparse.Point (r+1) → Sparse.Point (r+1) → Prop) := Sparse.pair _
  obtain ⟨y,l⟩ := P.earlier (P.initial 0 (by omega))
  exact (estimate pos S Q d (FinitePair.table P l)).trans (type_set_le (Set.Ioi y))

theorem seven (pos : 0<r) (S : Signature 0 r m) (Q : Presentation)
    (d : Aux.Refute (base S) (Aux.target Q)) :
    Q.otp ≤ Order.succ (roundRank (s:=r+3) (by omega) 7) :=
  (pair_bound pos S Q d).trans ((kappa_minimal (Source.pair (r+1))).trans (full_at_seven _))

theorem spectrum (pos : 0<r) (S : Signature 0 r m) :
    sSup {o | ∃ Q : Presentation, Aux.Refute (base S) (Aux.target Q) ∧ Q.otp=o} ≤
    Order.succ (roundRank (s:=r+3) (by omega) 7) := by
  apply csSup_le'
  rintro _ ⟨Q,p,rfl⟩
  exact seven pos S Q p

#print axioms estimate
#print axioms pair_bound
#print axioms seven
#print axioms spectrum
end OmegaY.PTO.Gap.Comp.Compact.Reduced
