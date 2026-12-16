import Recode.Transport

/-! Any extension of the family-level zero theory has the same
supremum with the two conventions. The strict cofinality argument
changes the program. It does not equate two proof predicates on one
index from extensional coincidence of standard comparisons. -/
namespace GapStudy.Recode
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap ThreeSort ThreeSort.Arithmetic ThreeSort.Arithmetic.Primitive
open History Fragments
variable {Γ : Set Formula} {p : Formula} {q : Declared.Order}

theorem prove_time (z : Tagged.T 0 ⊆ Γ) (d : derives Γ q)
    {T : Presented} (e : T.relation = before q.full) :
    Derives (calculus base woAll) (Γ ∪ liftFormula '' numberTruth)
      (liftFormula (inductionOn (indexOf (padded T).index))) := by
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D ne b t
  obtain ⟨h,a⟩ := (Tagged.T_models (d:=0) ne).mp (fun _ l => t _ (.inl (z l)))
  have m := (base_iff h ne).mp b
  have u : Valid W D (wo q) := sound (show Derives (calculus base woAll) Γ (wo q) from d)
    b (fun _ l => t _ (.inl l))
  have v := (WO_iff m q).mp ((lift_valid h ne _).mp u)
  have k : TrueArithmetic (Tagged.model h) :=
    fun p l => (lift_valid h ne p).mp (t _ (.inr ⟨p,l,rfl⟩))
  exact (lift_valid h ne _).mpr (induction_valid (faster m (both_outputs.mp a).1 k e v))

theorem extract (d : Derives (calculus base woAll) (Γ ∪ liftFormula '' numberTruth) p) :
    ∃ s : Set Formula, s.Finite ∧ s ⊆ numberTruth ∧
      Derives (calculus base woAll) (Γ ∪ liftFormula '' s) p := by
  obtain ⟨t,v,sub,proof⟩ := d.support
  let G := {q // q ∈ t ∩ liftFormula '' numberTruth}
  have pre : ∀ z : G, ∃ q, numberTruth q ∧ liftFormula q = z.val := fun z => z.property.2
  choose g e using pre
  letI : Finite G := v.inter_of_left _
  refine ⟨Set.range g,Set.finite_range _,?_,proof.mono ?_⟩
  · rintro _ ⟨z,rfl⟩
    exact (e z).1
  intro u l
  rcases sub l with h|h
  · exact .inl h
  let z : G := ⟨u,l,h⟩
  exact .inr ⟨g z,⟨z,rfl⟩,(e z).2⟩

theorem from_induction (z : Tagged.T 0 ⊆ Γ)
    {A : Presentation} (n : NoSearch A.index)
    (d : Derives (calculus base woAll) (Γ ∪ liftFormula '' numberTruth)
      (liftFormula (inductionOn (indexOf A.index)))) :
    ∃ T : Presented, proven reading Γ T ∧ A.otp < T.otp := by
  obtain ⟨s,f,u,h⟩ := extract d
  obtain ⟨T,j,l⟩ := protect n f u
  refine ⟨T,?_,l⟩
  change Derives (calculus base woAll) Γ (wo T.declared)
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D ne b t
  obtain ⟨a,_⟩ := (Tagged.T_models (d:=0) ne).mp (fun _ r => t _ (z r))
  have m := (base_iff a ne).mp b
  apply (lift_valid a ne _).mpr
  apply (WO_iff m _).mpr
  apply j _ m
  intro ext
  have v : ∀ p ∈ Γ ∪ liftFormula '' s, Valid W D p := by
    rintro _ (e|⟨p,e,rfl⟩)
    · exact t _ e
    exact (lift_valid a ne _).mpr (ext p e)
  have y := (lift_valid a ne _).mp (sound h b v)
  obtain ⟨X,r⟩ := m.existsSet
  obtain ⟨x⟩ := (Tagged.model a).num
  exact (real_inductionOn _ _ _).mp (y (fun _ => x) (fun _ => X) (fun _ => r))

theorem strict (z : Tagged.T 0 ⊆ Γ) (d : derives Γ q) :
    ∃ T : Presented, proven reading Γ T ∧ q.otp < T.otp := by
  obtain ⟨T,_,e,c⟩ := full_domain q.full
  obtain ⟨P,p,l⟩ := from_induction z (no_search T) (prove_time z d e)
  exact ⟨P,p,((q.bound.trans_eq c).trans (le_padded T)).trans_lt l⟩

theorem equivalent (z : Tagged.T 0 ⊆ Γ) :
    size reading Γ = size convention Γ := by
  refine le_antisymm (below_recursive Γ) (Fragments.upper _ ?_)
  intro q h
  obtain ⟨T,p,t⟩ := strict z h
  exact t.le.trans (instance_le _ p)

theorem separate (z : Tagged.T 0 ⊆ Γ) (d : derives Γ q) : q.otp < size convention Γ := by
  rw [← equivalent z]
  obtain ⟨T,p,t⟩ := strict z d
  exact t.trans_le (instance_le _ p)

theorem level (r : ℕ) :
    size reading (Tagged.T r) = size convention (Tagged.T r) :=
  equivalent (Tagged.mono (Nat.zero_le _))

theorem total :
    size reading Tagged.Z = size convention Tagged.Z := equivalent (Tagged.included _)

#print axioms strict
#print axioms equivalent
#print axioms separate
#print axioms level
#print axioms total
end GapStudy.Recode
