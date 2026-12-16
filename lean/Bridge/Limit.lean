import Bridge.Reflection

/-! A directed system of consequences of incompatible height theories.
No common model for the literal union is used. Index i in the source
calculus denotes physical dimension i+1. -/
namespace GapStudy
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Thin.Bare
open OmegaY.PTO.Gap.Reduct
variable {φ : Formula} {i j k r : ℕ} {T : Set Formula}

/-- Each stage requires only the common base and the translated
reflection instances for the arities strictly below its index. -/
def stage (d : ℕ) : Set Formula :=
  {p | Bare.Base p ∨ ∃ k < d, ∃ r, p = reflectAx k r}

def core := ⋃ d, stage d

def tailTh (d : ℕ) : Set Formula :=
  {p | ∀ i, d ≤ i → ded (theory true i) p}

/-- This is a set of consequences, with no effectivity claim for its
membership problem. A separate explicit axiom scheme is given by core. -/
def eventual := ⋃ d, tailTh d

theorem stage_mono : Monotone stage := by
  rintro i j l p (b|⟨k,h,r,rfl⟩)
  · exact .inl b
  exact .inr ⟨k,h.trans_le l,r,rfl⟩

theorem tail_mono : Monotone tailTh :=
  fun _ _ h _ p i l => p i (h.trans l)

theorem from_stage (h : i ≤ j) (a : ded (stage i) φ) : ded (theory true j) φ := by
  apply a.cut
  rintro _ (b|⟨k,l,r,rfl⟩)
  · exact .hyp (base_in b _ _)
  exact high_reflection r (l.trans_le h)

theorem core_iff : φ ∈ core ↔ Bare.Base φ ∨ ∃ k r, φ = reflectAx k r := by
  constructor
  · intro p
    obtain ⟨d,b|⟨k,_,r,e⟩⟩ := Set.mem_iUnion.mp p
    · exact .inl b
    exact .inr ⟨k,r,e⟩
  rintro (b|⟨k,r,e⟩)
  · exact Set.mem_iUnion.mpr ⟨0,.inl b⟩
  exact Set.mem_iUnion.mpr ⟨k+1,.inr ⟨k,Nat.lt_succ_self _,r,e⟩⟩

theorem core_support : ded core φ ↔ ∃ d, ded (stage d) φ :=
  directed_proof (F:=stage) (fun h _ p => p.mono (stage_mono h))

theorem eventual_proof :
    ded eventual φ ↔ ∃ d, ∀ i, d ≤ i → ded (theory true i) φ := by
  constructor
  · intro p
    obtain ⟨d,h⟩ := (directed_proof (F:=tailTh) (K:=Readback.thin ∅)
      (fun l _ q => q.mono (tail_mono l))).mp p
    exact ⟨d,fun i l => h.cut (fun _ a => a i l)⟩
  rintro ⟨d,h⟩
  exact .hyp (Set.mem_iUnion.mpr ⟨d,h⟩)

theorem eventually_core (h : ded core φ) : ded eventual φ := by
  obtain ⟨d,p⟩ := core_support.mp h
  exact eventual_proof.mpr ⟨d,fun _ l => from_stage l p⟩

theorem eventual_programs (Q : Declared.Order) :
    proves eventual Q ↔ ∃ d, ∀ i, d ≤ i → Original.proves i Q :=
  eventual_proof

theorem bounded_eventual {Q : Declared.Order} (h : proves eventual Q) :
    Q.otp < omegaType := by
  obtain ⟨d,f⟩ := (eventual_programs Q).mp h
  exact (Original.rank_le (f d le_rfl)).trans_lt (Original.strict_upper d)

theorem reflect_first (k r : ℕ) : (reflectAx k r).firstOrder :=
  Eliminate.first (tr_pure _)

theorem core_first (h : φ ∈ core) : φ.firstOrder := by
  rcases core_iff.mp h with b|⟨k,r,rfl⟩
  · exact b.first
  exact reflect_first k r

theorem stage_first (h : φ ∈ stage i) : φ.firstOrder :=
  core_first (Set.mem_iUnion.mpr ⟨_,h⟩)

theorem read_strong {P : Presentation} {Γ : Set Formula}
    (pure : ∀ p ∈ T, p.firstOrder) (base : ∀ p, Bare.Base p → p ∈ T)
    (inc : ∀ q ∈ Γ, translate q ∈ T)
    (p : Proven strongBase Γ P) : proves T (Declared.ofFull P) := by
  apply (Bare.proof_iff pure _).mpr
  intro U _ V m
  obtain ⟨M⟩ := base_iff.mp (fun p h => m p (base p h))
  let H := M.toHeadData
  letI : Nonempty (Num V) :=
    ⟨⟨_,(H.numbers _).mpr H.least.1.1.choose_spec.1⟩⟩
  have ar : ModelOf paBase (Eliminate.relation H) (Reals V) := by
    obtain ⟨_,g⟩ := Bare.named H
    rw [←Eliminate.tests_eq]
    exact g.frame.aca
  have d : Derives strongBase Γ (Descent.paperWO P.index) :=
    (Descent.strong_paper _).single_cut p
  have h := sound d ar.base (fun q e => (valid_translation H q).mp (m _ (inc q e)))
  apply (valid_translation H _).mpr
  intro σ ζ hζ
  exact (Declared.full_formula P.index).mp (h σ ζ hζ)

theorem same_program {P : Presentation} (h : Proven strongBase unionTheory P) :
    proves core (Declared.ofFull P) := by
  apply read_strong (fun _ w => core_first w) (fun _ w => core_iff.mpr (.inl w)) _ h
  intro q m
  obtain ⟨k,r,rfl⟩ := Set.mem_iUnion.mp m
  exact core_iff.mpr (.inr ⟨k,r,rfl⟩)

theorem common_witness (k r : ℕ) :
    ∃ P : Presentation, NoSearch P.index ∧ Ordinal.type (Fair.Lt k r) ≤ P.otp ∧
      proves (stage (k+1)) (Declared.ofFull P) ∧
      ∀ i, k+1 ≤ i → Original.proves i (Declared.ofFull P) := by
  obtain ⟨P,t,p,g⟩ := Single.one_strong k r
  have w : proves (stage (k+1)) (Declared.ofFull P) := by
    apply read_strong (fun _ e => stage_first e) (fun _ a => .inl a) _ p
    intro q h
    rw [Set.mem_singleton_iff.mp h]
    exact .inr ⟨k,Nat.lt_succ_self _,r,rfl⟩
  exact ⟨P,t,g,w,fun _ l => from_stage l w⟩

theorem finite_bounds (k : ℕ) :
    b (k+1) ≤ pto (stage (k+1)) ∧ pto (stage (k+1)) ≤ Original.pto (k+1) ∧
    Original.pto (k+1) < omegaType := by
  refine ⟨?_,pto_le fun Q h => Original.rank_le (A:=Q) (from_stage le_rfl h),Original.strict_upper _⟩
  apply (fixed_fair_lub k).2
  rintro _ ⟨r,rfl⟩
  obtain ⟨P,_,l,p,_⟩ := common_witness k r
  exact l.trans ((Declared.full_le P).trans (otp_le p))

theorem core_low : omegaType ≤ pto core := by
  rw [omega_exact_strong.2]
  apply csSup_le'
  rintro _ ⟨P,p,rfl⟩
  exact (Declared.full_le P).trans (otp_le (same_program p))

theorem comparison :
    pto core = omegaType ∧ pto eventual = omegaType ∧
    pto eventual = (⨆ i, Original.pto i) := by
  have u : pto core ≤ pto eventual :=
    pto_le fun Q d => otp_le (Q:=Q) (eventually_core d)
  have h : pto eventual ≤ omegaType := pto_le fun _ d => (bounded_eventual d).le
  have v := le_antisymm h (core_low.trans u)
  exact ⟨le_antisymm (u.trans h) core_low,v,v.trans Original.sup_eq_omega.symm⟩

#print axioms from_stage
#print axioms core_support
#print axioms eventual_proof
#print axioms same_program
#print axioms common_witness
#print axioms finite_bounds
#print axioms comparison
end GapStudy
