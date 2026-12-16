import GapNext.WeakAxiom

/-! The actual finitary theory in the same tagged Hilbert calculus as the three-sorted fragments. -/
namespace GapStudy.GapNext.Weak
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

/-- The weak order is supplied by real codes on numbers.
There is no choice axiom and no extra induction scheme. -/
def W : Set Formula := Tagged.T 0 ∪ Set.range (fun p => Tagged.statement (Syntax.axiomFor p))

theorem semantics (p : ThreeSort.Full) :
    Derives (calculus base woAll) W (Tagged.statement p) ↔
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

theorem weak_wo (q : Declared.Order) :
    derives W q ↔ ∀ (M : ThreeSort.Model) (B : Local.Ground M), Scheme B → WO M q := by
  let p := Descent.declaredWO q.dom q.rel
  refine (semantics (.low (embed p id id))).trans ?_
  exact forall_congr' fun M => forall_congr' fun B => forall_congr' fun _ =>
    (low_iff M p).trans (WO_iff B.ar.model q)

theorem low_weak (q : Declared.Order) (d : derives (Tagged.T 0) q) : derives W q :=
  Derives.mono d Set.subset_union_left

variable {B : Local.Ground M} {I E : M.R} {F G : M.F} {i j : M.N} {x : M.R}

theorem Restricts.entry (k : Restricts B I E F i G) :
    Bit B G j x ↔ Bit B F j x ∧ M.lower j I ∧ Before B E j i := by
  refine (k _).trans (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨u,t,e,y,h⟩
    obtain ⟨rfl,rfl⟩ := inject B h
    exact ⟨t,e⟩
  exact fun h => ⟨j,h.1,h.2,x,rfl⟩

theorem Restricts.unique {A : M.F} (p : Restricts B I E F i G) (r : Restricts B I E F i A) :
    G=A := M.fam_ext fun z => (p z).trans (r z).symm

#print axioms semantics
#print axioms weak_wo
#print axioms low_weak
#print axioms Restricts.entry
end GapStudy.GapNext.Weak

