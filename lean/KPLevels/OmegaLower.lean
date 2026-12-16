import KPLevels.PhaseRecursion

/-! Transfer the actual WO programs of every finite-dimensional
thin theory, preserving both program indices. -/
namespace GapStudy.Phases
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function Reduct Thin Thin.HeadClock BoundedDef
open HeadClock.NameCode (pack pair pair_inj pair_graph)
open OldInduction (old)
noncomputable section
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
attribute [local instance] indexOrder

variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

theorem transfer [Nonempty N] (m : ModelOf paBase W D)
    (A : Thin.Model true k V) (p : RankTransfer.Placement A.toHeadData W D)
    {Q : Declared.Order} (pr : Original.proves k Q) :
    IsStrictTotalOrder {x // Descent.inside W Q.dom x} (fun x y => W Q.rel x.val y.val) ∧
      Descent.OnDomain W D Q.dom Q.rel := by
  letI : Nonempty U := ⟨A.omega⟩
  let H := A.toHeadData
  have v := sound pr (fun _ e => (Set.notMem_empty _ e).elim)
    (Thin.model_iff.mpr ⟨A⟩)
  obtain ⟨s,_⟩ := (Original.valid_wo A Q).mp v
  let f : {x // Descent.inside W Q.dom x} →
      {x // Descent.inside (Eliminate.relation H) Q.dom x} :=
    fun x => ⟨p.e x.val,(p.agree_dom _ _).mpr x.property⟩
  refine ⟨?_,(Descent.restrict_iff m Q.dom Q.rel).mp ?_⟩
  · exact {
      irrefl := fun x l => s.irrefl (f x) ((p.agree _ _ _).mpr l)
      trans := fun x y z l t => (p.agree _ _ _).mp
        (s.trans (f x) (f y) (f z) ((p.agree _ _ _).mpr l) ((p.agree _ _ _).mpr t))
      trichotomous := fun x y l t =>
        Subtype.ext (p.e.injective (congrArg Subtype.val
          (s.trichotomous (f x) (f y) (mt (p.agree _ _ _).mp l) (mt (p.agree _ _ _).mp t))))
    }
  have u := RankTransfer.back A p Q v
  exact fun X e g => u X e fun x step => g x fun y h =>
    step y ((Declared.within h.1 h.2.1).mpr h.2.2)

#print axioms transfer
end
end GapStudy.Phases

namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
open Reduct Thin Thin.HeadClock
noncomputable section
variable {G : Local.Ground B}
open Windowed NameEval NameEval.Schedule
namespace Wide
variable {k : ℕ}
attribute [local instance] ordNum
open SetTree.Build.Relative

theorem promote (w : RealClock.Scheme G) (k : ℕ) :
    ∃ (U : Type) (T : ℕ → U → U → Prop) (M : Thin.Model true k T),
      Nonempty (RankTransfer.Placement M.toHeadData B.pred (Arithmetic.Reals B)) := by
  letI := B.num
  letI := B.real
  rcases dichotomy G.ar with t|⟨a,h⟩
  · let N := Rich.ground G t
    exact Schedule.promotes k (base G) N.vl N.ac N.hc N.no (Rich.placed G)
      (solve w (Schedule.elementary k))
  obtain ⟨b,l,e,_⟩ := h.boundary
  let p : SecondCase.Data a b := ⟨h,l,e⟩
  let Y : OldDef.Base := ⟨_,_,p.head⟩
  let j := Weak.Finite.plain (M:=B) (n:=0) Fin.elim0 G
  exact Schedule.promotes k Y (SecondCase.Data.vl a b)
    (SecondCase.Data.choice a b) (SecondCase.Data.hc a b) p.no
    ((Bare.Shell.secondCopy j p).placement j)
    (p.solves k (Schedule.process k Y) (OldDef.Hist.Elementary.step (Schedule.elementary k) Y))

#print axioms promote
end Wide
end
end GapStudy.GapNext.Rich

namespace GapStudy.RealClock
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
open GapStudy.GapNext
noncomputable section
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

theorem from_dimension {Q : Declared.Order} {k : ℕ} (h : Original.proves k Q) : derives R Q := by
  apply (real_wo _).mpr
  intro M G e
  letI := M.num
  obtain ⟨_,_,A,⟨p⟩⟩ := Rich.Wide.promote e k
  obtain ⟨m,v⟩ := Phases.transfer G.ar.model A p h
  exact ⟨m,(min_iff G.ar.model _).mpr v⟩

theorem omega_lower : OmegaY.PTO.omegaType ≤ Fragments.size convention R := by
  rw [←Original.sup_eq_omega]
  apply ciSup_le
  intro k
  refine csSup_le' ?_
  rintro _ ⟨Q,p,rfl⟩
  exact Fragments.instance_le convention (from_dimension p)

#print axioms from_dimension
#print axioms omega_lower
end
end GapStudy.RealClock
