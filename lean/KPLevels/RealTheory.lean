import KPLevels.RealClock

/-! The real-subdomain version uses exactly the same
three-sorted arithmetic and underlying deductive calculus
as the fixed countable-ordinal version. -/
namespace GapStudy.RealClock
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
open GapStudy.GapNext
noncomputable section
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

def R : Set Formula := Tagged.T 0 ∪ Set.range (fun p => Tagged.statement (Syntax.axiomFor p))

theorem semantics (p : ThreeSort.Full) :
    Derives (calculus base woAll) R (Tagged.statement p) ↔
      ∀ (M : ThreeSort.Model) (B : Local.Ground M), Scheme B →
        ∀ ρ : ThreeSort.Env M, p.eval ρ := by
  constructor
  · intro d M B h
    apply (Tagged.statement_back M p).mp
    apply sound d (base_back (M:=M) B.ar.model)
    rintro q (t|⟨s,rfl⟩)
    · exact T_back (zero_iff.mpr B.low) q t
    exact (Tagged.statement_back M _).mpr ((Syntax.all_iff B).mpr h s)
  intro t
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ V D ne b g
  obtain ⟨h,q⟩ := (Tagged.T_models ne (d:=0)).mp (fun a d => g a (.inl d))
  obtain ⟨B⟩ := Local.ground ((base_iff h ne).mp b) q
  refine (Tagged.statement_iff h ne p).mpr (t _ B ((Syntax.all_iff B).mp ?_))
  intro s
  exact (Tagged.statement_iff h ne _).mp (g _ (.inr ⟨s,rfl⟩))

theorem real_wo (q : Declared.Order) :
    derives R q ↔ ∀ (M : ThreeSort.Model) (B : Local.Ground M), Scheme B → WO M q := by
  let p := Descent.declaredWO q.dom q.rel
  refine (semantics (.low (embed p id id))).trans ?_
  exact forall_congr' fun M => forall_congr' fun B => forall_congr' fun _ =>
    (low_iff M p).trans (WO_iff B.ar.model q)


theorem low : Tagged.T 0 ⊆ R := Set.subset_union_left
theorem level (Q : Declared.Order) (p : derives (Tagged.T 0) Q) : derives R Q :=
  Derives.mono p low

#print axioms real_wo
end
end GapStudy.RealClock
