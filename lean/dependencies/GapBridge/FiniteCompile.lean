import GapBridge.FiniteInduction
import GapBridge.FiniteBody
import OneYTruth.Gap.AuxTransfer

/-!
Adapted from Phyrion1343/WO-PTO-Lean, revision
e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
Source modules: CompCompiler.
Changes: weaker starting edge, reindexed prices, and a bound
for each fixed signature. See the finite-multiples note.
-/
/-! Compilation of the entire finite auxiliary calculus (§§3–6).
The initial point supplies an ordinal name by one allocation. There is
no initial predicate table, external oracle or assumption on the order
presented to the resulting challenge machine. -/
namespace OmegaY.PTO.Gap.Comp.Compact
open Aux OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA
variable {K r m D : ℕ} {X : Type} [LinearOrder X]
namespace Setup

def initial (T : Setup K r m D X) (x : ℕ) : T.State where
  b := T.W.E
  points := {T.W.p,T.A.sep}
  ord := ∅
  slot := fun _ _ => T.W.p
  tickets := {x}
  middle := by simp
  below := by
    intro a h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact T.W.lt
    · exact T.A.small.trans T.W.lt
  first := by simp
  inside := by simp
  active := by simp
  high := by simp
  across := by simp

theorem initial_pay (T : Setup K r m D X) (x n : ℕ) :
    T.Pay (T.initial x) (T.ordBudget n) := by
  have a : (T.initial x).Site T.W.p :=
    ⟨⟨T.A.small,by simp [initial]⟩,by simp [initial]⟩
  refine ⟨_,a,T.W.initial _ ?_ _ (T.fixed_fit _ _ T.A.small) (.inr (Anchors.constant_low K _))⟩
  change T.lane (r+2)<T.last+1
  simp [lane]

variable [WellFoundedLT X]

theorem supplies (T : Setup K r m D X) (more : r<T.last) (p : F K r m) (h : p ∈ theory T.sig) :
    T.data.supplies p := by
  change Aux.Axiom T.sig p at h
  cases h with
  | law h => exact laws T.numeric T.lawOps h
  | arithmetic h => exact T.numeric.arithmetic h
  | natInd => exact Numeric.natInd (N:=T.numeric)
  | comprehension i j p h => exact T.comprehension i j p h
  | ordInd i j p ne free => exact T.ordInd more i j p ne free
  | bounded n i j p ne free => exact T.bounded n i j p ne free
  | recurs i => exact T.recursion i

theorem kickoff (T : Setup K r m D X) (Q : Presentation) (eq : T.P = Q.lt)
    {Γ : Theory K r m} (available : ∀ p ∈ Γ, T.data.supplies p)
    (d : Refute Γ (Aux.target Q)) (x : ℕ) : Answer Q.lt T.W.E {x} := by
  have c := Data.tableau T.rules available d
  have b := T.comprehension 0 1 (F.atom (.mem 0 0)).neg (by
    simp [F.neg,F.bot,F.free,Atom.used])
  let N : Numeric T.data Q.lt := eq ▸ T.numeric
  obtain ⟨n,a⟩ := Numeric.target N b c
  obtain ⟨u,f,z,step,_,_⟩ := spawn_static (T.initial_pay x (n+1))
    (T.fixed_lt (r+2) (Nat.lt_succ_self n)) 0
  let v : Store K r m X := ⟨fun _ => 0,fun _ => .outside,fun _ => z⟩
  have ok : Ready u u.b v := by
    intro s i
    cases s with
    | num | set => trivial
    | ord => exact name step.new
  have tk : N.ticket u x := by
    have h : T.numeric.ticket u x := by
      change x ∈ u.tickets
      rw [← step.eq]
      exact Set.mem_singleton _
    have transfer (P : ℕ → ℕ → Prop) (e : T.P = P) :
        (show Numeric T.data P from e ▸ T.numeric).ticket u x := by
      cases e
      exact h
    exact transfer _ eq
  rw [← eq]
  exact step.raise (a _ v x step.pay ok tk)

theorem start (T : Setup K r m D X) (more : r<T.last) (Q : Presentation) (eq : T.P = Q.lt)
    (d : Refute (theory T.sig) (Aux.target Q)) (x : ℕ) : Answer Q.lt T.W.E {x} :=
  T.kickoff Q eq (T.supplies more) d x

end Setup


theorem estimate {K r m : ℕ} (pos : 0<r) (S : Signature K r m) (Q : Presentation)
    (d : Refute (theory S) (Aux.target Q)) [WellFoundedLT X] (W : OpenBands (K+1) (r+2) X) :
    Q.otp ≤ Ordinal.type ((· < ·) : X → X → Prop) := by
  letI := Q.wo
  let Z := Core.saturate W
  obtain ⟨A⟩ := locations Z (by omega)
  let D := max 20 (Finset.univ.sup fun i => (S.body i).shape.depth)
  have depth (i) : (S.body i).shape.depth ≤ D :=
    le_trans (Finset.le_sup (f:=fun i => (S.body i).shape.depth) (Finset.mem_univ i))
      (le_max_right _ _)
  let T : Setup K r m D X := ⟨r+1,by omega,Z,Core.saturated W,A,pos,S,depth,le_max_left _ _,Q.lt⟩
  exact (machine Q.lt Z.E (T.start (by change r<r+1;omega) Q rfl d)).bound

def forget (W : Bands K r X) : OpenBands K r X where
  R := W.R
  p := W.p
  E := W.E
  lt := W.lt
  valid h := W.valid h
  initial _ l _ f _ := W.start l f
  weaken h f l := W.weaken h f l
  reflect f x := W.reflect f x

theorem bands_bound (pos : 0<r) (S : Signature K r m) (Q : Presentation)
    (d : Refute (theory S) (Aux.target Q)) : Q.otp ≤ mu (K+1) (r+2) := by
  obtain ⟨Y,o,w,c,⟨W⟩,h⟩ := (minimum (K+1) (r+2)).1
  rw [←h];exact estimate pos S Q d (forget W)

#print axioms estimate
#print axioms bands_bound
end OmegaY.PTO.Gap.Comp.Compact
