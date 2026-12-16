import IBLPShift.Ranks
import Bridge.External

/-!
An interface for a future formalization, not a formalization of the
three-sorted calculus itself. The formula language and presentation
class are explicit parameters. All references to D and its children
are to the actual IBLP030 operation and strict ranks.
-/
namespace GapStudy.Fragments
open IBLP IBLP.WF030 IBLP.Shift
open OneY.PairPTO.Calibration
variable {S P : Type}

/-- P is to contain the actual presentations allowed in the chosen
WO convention. It need not consist of programs on the full domain. -/
structure Convention (S P : Type) where
  rules : Calculus S
  wo : P → S
  ot : P → Ordinal.{0}

variable (C : Convention S P)
def proven (T : Set S) (q : P) := Derives C.rules T (C.wo q)
noncomputable def size (T : Set S) :=
  sSup {a : Ordinal.{0} | ∃ q, proven C T q ∧ C.ot q = a}

theorem instance_le {T : Set S} {q : P} (p : proven C T q) : C.ot q ≤ size C T := by
  have b : BddAbove {a : Ordinal.{0} | ∃ q, proven C T q ∧ C.ot q = a} := by
    apply (Ordinal.bddAbove_of_small (s:=Set.range C.ot)).mono
    rintro _ ⟨q,_,rfl⟩
    exact ⟨q,rfl⟩
  exact le_csSup b ⟨q,p,rfl⟩

theorem upper {T : Set S} {a : Ordinal.{0}} (p : ∀ q, proven C T q → C.ot q ≤ a) :
    size C T ≤ a := by
  apply csSup_le'
  rintro _ ⟨q,h,rfl⟩
  exact p q h

/-- The index j denotes the positive level j+1. Inclusion of the
deductive closures suffices. Normalization can replace axioms by
derivable formulas rather than requiring literal membership. -/
structure Tower (Z : Set S) (T : ℕ → Set S) : Prop where
  higher : ∀ {i j}, i ≤ j → ∀ {p}, Derives C.rules (T i) p → Derives C.rules (T j) p
  normalize : ∀ p ∈ Z, ∃ j, Derives C.rules (T j) p
  includeLevel : ∀ j, ∀ p ∈ T j, Derives C.rules Z p

variable {Z : Set S} {T : ℕ → Set S}

theorem support (a : Tower C Z T) (p : S) :
    Derives C.rules Z p ↔ ∃ j, Derives C.rules (T j) p := by
  constructor
  · intro d
    apply (directed_proof (K:=C.rules) (F:=T) a.higher).mp
    apply d.cut
    intro q e
    obtain ⟨j,r⟩ := a.normalize q e
    exact r.mono (Set.subset_iUnion T j)
  rintro ⟨j,d⟩
  exact d.cut (a.includeLevel j)

theorem limit (a : Tower C Z T) : size C Z = ⨆ j, size C (T j) := by
  apply le_antisymm
  · apply upper
    intro q h
    obtain ⟨j,r⟩ := (support C a _).mp h
    exact (instance_le C (q:=q) r).trans (le_ciSup Ordinal.bddAbove_of_small j)
  apply ciSup_le
  intro j
  exact upper C fun q h => instance_le C (q:=q) ((support C a _).mpr ⟨j,h⟩)

/-- A is the per-external-child lower bound. B is a proof-by-proof
strict upper bound. Neither involves a uniform internal quantifier. -/
def A (T : Set S) (X : Diagram) :=
  ∀ u : ℕ, ∃ q, proven C T q ∧ R (op X u) < C.ot q
def B (T : Set S) (X : Diagram) :=
  ∀ q, proven C T q → C.ot q < R X

theorem lower {L : Set S} {X : Diagram} (h : Sound X) (l : A C L X) :
    R X ≤ size C L := by
  apply le_of_forall_lt
  intro a b
  obtain ⟨u,r,_⟩ := lt_step h b
  obtain ⟨q,p,t⟩ := l u
  exact (r.trans_lt t).trans_le (instance_le C p)

def point (j : ℕ) := op D (j+2)

theorem levels_cofinal : R D = ⨆ j, R (point j) := expand_lim sound030 (by decide)

theorem sharp (j : ℕ) (l : A C (T j) (point j)) (u : B C (T j) (point j)) :
    size C (T j) = R (point j) :=
  le_antisymm (upper C fun q h => (u q h).le) (lower C (sound030.next _) l)

/-- The total result does not require tight indices for individual
fragments. A single finite bound for each proof, with arbitrary slack,
suffices, and the lower witnesses may live at varying levels. -/
theorem total (a : Tower C Z T)
    (l : ∀ j, ∃ k, A C (T k) (point j))
    (u : ∀ k q, proven C (T k) q → ∃ i, C.ot q ≤ R (point i)) :
    size C Z = R D := by
  rw [limit C a,levels_cofinal]
  apply le_antisymm
  · apply ciSup_le
    intro k
    apply upper
    intro q h
    obtain ⟨i,t⟩ := u k q h
    exact t.trans (le_ciSup Ordinal.bddAbove_of_small i)
  apply ciSup_le
  intro j
  obtain ⟨k,h⟩ := l j
  exact (lower C (sound030.next (j+2)) h).trans (le_ciSup Ordinal.bddAbove_of_small k)

theorem total_of_sharp (a : Tower C Z T)
    (levels : ∀ j, size C (T j) = R (point j)) : size C Z = R D := by
  rw [limit C a,levels_cofinal]
  exact iSup_congr levels

#print axioms support
#print axioms limit
#print axioms levels_cofinal
#print axioms sharp
#print axioms total
#print axioms total_of_sharp
end GapStudy.Fragments
