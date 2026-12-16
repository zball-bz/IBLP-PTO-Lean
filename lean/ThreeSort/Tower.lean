import ThreeSort.Statements
import Bridge.Fragments

/-! Specialize the finite support argument to actual tagged comprehension
formulas and the upstream Hilbert rules. Everything is uniform in the
additional common non-comprehension axioms and in the readout of WO. -/
namespace GapStudy.ThreeSort.Tagged
open OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy.Fragments

def Z : Set Formula := {p | Shape p ∨ ∃ k q, p = ca k q}

def T (d : ℕ) : Set Formula :=
  {p | Shape p ∨ ∃ k, ∃ q : Front, q.level ≤ d ∧ p = ca k q.full}

/-- The family-only presentation still includes low number-set
comprehension. Without it the following reduction would not apply. -/
def Family (d : ℕ) : Set Formula :=
  {p | Shape p ∨ (∃ q, p = ca .num (.low q)) ∨
      ∃ q : Front, q.level ≤ d ∧ p = ca .real q.full}

variable {U : Type} {W : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
  {d j : ℕ}

theorem Z_models [Nonempty U] (ne : ∃ A, D A) :
    (∀ p ∈ Z, Valid W D p) ↔ ∃ h : Sorted W, FullCA (model h) := by
  constructor
  · intro b
    have h := (shape_iff ne).mp (fun p l => b p (.inl l))
    exact ⟨h,fun k q => (ca_iff h ne _ _).mp (b _ (.inr ⟨k,q,rfl⟩))⟩
  rintro ⟨h,m⟩ p (l|⟨k,q,rfl⟩)
  · exact (shape_iff ne).mpr h _ l
  exact (ca_iff h ne _ _).mpr (m k q)

theorem T_models [Nonempty U] (ne : ∃ A, D A) :
    (∀ p ∈ T d, Valid W D p) ↔ ∃ h : Sorted W, LevelCA (model h) d := by
  constructor
  · intro b
    have h := (shape_iff ne).mp (fun p l => b p (.inl l))
    exact ⟨h,fun k q l => (ca_iff h ne _ _).mp (b _ (.inr ⟨k,q,l,rfl⟩))⟩
  rintro ⟨h,m⟩ p (l|⟨k,q,t,rfl⟩)
  · exact (shape_iff ne).mpr h _ l
  exact (ca_iff h ne _ _).mpr (m k q t)

theorem Family_models [Nonempty U] (ne : ∃ A, D A) :
    (∀ p ∈ Family d, Valid W D p) ↔ (∀ p ∈ T d, Valid W D p) := by
  rw [T_models ne]
  constructor
  · intro b
    have h := (shape_iff ne).mp (fun p l => b p (.inl l))
    exact ⟨h,both_outputs.mpr
      ⟨fun q => (ca_iff h ne _ _).mp (b _ (.inr (.inl ⟨q,rfl⟩))),
       fun q l => (ca_iff h ne _ _).mp (b _ (.inr (.inr ⟨q,l,rfl⟩)))⟩⟩
  rintro ⟨h,m⟩ p (l|⟨q,rfl⟩|⟨q,t,rfl⟩)
  · exact (shape_iff ne).mpr h _ l
  · exact (ca_iff h ne _ _).mpr ((both_outputs.mp m).1 q)
  exact (ca_iff h ne _ _).mpr (m .real q t)

theorem mono (l : d ≤ j) : T d ⊆ T j := by
  rintro _ (e|⟨k,q,v,rfl⟩)
  · exact .inl e
  exact .inr ⟨k,q,Nat.le_trans v l,rfl⟩

theorem included (d : ℕ) : T d ⊆ Z := by
  rintro _ (e|⟨k,q,_,rfl⟩)
  · exact .inl e
  exact .inr ⟨k,q.full,rfl⟩

variable {base : Set Formula} {wo : Nat.Partrec.Code → Formula}

theorem same_derivations (p : Formula) :
    Derives (calculus base wo) (Family d) p ↔ Derives (calculus base wo) (T d) p := by
  rw [derives_iff,derives_iff]
  constructor
  · intro a U n W D e b m
    exact a W D e b ((Family_models e).mpr m)
  intro a U n W D e b m
  exact a W D e b ((Family_models e).mp m)

/-- One instance admits a syntactically computed level. -/
theorem normalize_ca (k : Kind) (p : Full) :
    Derives (calculus base wo) (T p.normalize.level) (ca k p) := by
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D ne _ b
  obtain ⟨h,t⟩ := (T_models ne).mp b
  exact (ca_iff h ne k p).mpr (normalized_ca t k p le_rfl)

theorem normalized_axiom {p : Formula} (m : p ∈ Z) :
    ∃ j, Derives (calculus base wo) (T (j+1)) p := by
  rcases m with e|⟨k,q,rfl⟩
  · exact ⟨0,.hyp (.inl e)⟩
  exact ⟨q.cost,(normalize_ca k q).mono (mono q.level_le)⟩

variable {P : Type}

def reading (base : Set Formula) (wo : Nat.Partrec.Code → Formula)
    (read : P → Formula) (ot : P → Ordinal.{0}) : Convention Formula P :=
  ⟨calculus base wo,read,ot⟩

theorem tower (base : Set Formula) (wo : Nat.Partrec.Code → Formula)
    (read : P → Formula) (ot : P → Ordinal.{0}) :
    Tower (reading base wo read ot) Z (fun j => T (j+1)) where
  higher l _ d := d.mono (mono (Nat.succ_le_succ l))
  normalize _ h := normalized_axiom h
  includeLevel _ _ h := .hyp (included _ h)

theorem finite_proof (p : Formula) : Derives (calculus base wo) Z p ↔
    ∃ j, Derives (calculus base wo) (T (j+1)) p :=
  support _ (tower base wo (fun _ : Unit => p) (fun _ => 0)) p

theorem finite_proof_family (p : Formula) : Derives (calculus base wo) Z p ↔
    ∃ j, Derives (calculus base wo) (Family (j+1)) p := by
  simp_rw [finite_proof,same_derivations]

theorem supremum (base : Set Formula) (wo : Nat.Partrec.Code → Formula)
    (read : P → Formula) (ot : P → Ordinal.{0}) :
    size (reading base wo read ot) Z =
      ⨆ j, size (reading base wo read ot) (T (j+1)) :=
  limit _ (tower base wo read ot)

/-- Only the actual history estimates remain parameters to this
logical reduction. No comparison with iBLP is proved by normalization. -/
theorem reduce (base : Set Formula) (wo : Nat.Partrec.Code → Formula)
    (read : P → Formula) (ot : P → Ordinal.{0})
    (l : ∀ j, ∃ k, A (reading base wo read ot) (T (k+1)) (point j))
    (u : ∀ k q, proven (reading base wo read ot) (T (k+1)) q →
      ∃ i, ot q ≤ IBLP.Shift.R (point i)) :
    size (reading base wo read ot) Z = IBLP.Shift.R IBLP.D :=
  total _ (tower base wo read ot) l u

#print axioms Z_models
#print axioms T_models
#print axioms same_derivations
#print axioms normalize_ca
#print axioms tower
#print axioms finite_proof
#print axioms finite_proof_family
#print axioms supremum
#print axioms reduce
end GapStudy.ThreeSort.Tagged
