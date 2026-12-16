import YNext.GameExchange

/-! The moving-endpoint operations are local formulas. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

variable {δ : Hull.Gate B} {a b c : Ord B}

variable {E : Exchange B} {α β : Y→Ord B}


theorem view_Locus (E : Exchange B) (k : Place B Γ α) :
    Def B.H Γ (fun z => E.Locus (α z)) := by unfold Exchange.Locus;inside_form

theorem view_swapAxis (E : Exchange B) (k : Place B Γ α) :
    Place B Γ (fun z => E.swapAxis (α z)) := by
  refine makeOrd ?_
  intro J Δ π q v e
  have hv : Place B Δ (fun z => α (π z)) := k.comp π q
  have h : Def B.H Δ (fun z => (α (π z)=E.source ∧ E.target=v z) ∨
      (α (π z)≠E.source ∧ α (π z)=v z)) := by inside_form
  exact h.congr fun z => by unfold Exchange.swapAxis;split <;> simp_all only [ne_eq,
    not_false_eq_true,true_and,false_and,or_false,false_or,not_true_eq_false]

theorem axis_min (k : Place B Γ α) (l : Place B Γ β) :
    Place B Γ (fun z => min (α z) (β z)) := by
  refine makeOrd ?_
  intro J Δ π q v e
  have hv : Place B Δ (fun z => α (π z)) := k.comp π q
  have hw : Place B Δ (fun z => β (π z)) := l.comp π q
  have h : Def B.H Δ (fun z => (α (π z)≤β (π z) ∧ α (π z)=v z) ∨
      (β (π z)<α (π z) ∧ β (π z)=v z)) := by inside_form
  exact h.congr fun z => by
    rcases le_or_gt (α (π z)) (β (π z)) with p|p
    · simp only [min_eq_left p,p,p.not_gt,true_and,false_and,or_false]
    simp only [min_eq_right p.le,p,p.not_ge,true_and,false_and,false_or]

theorem view_Ready (E : Exchange B) (k : Seen B Γ t₁) :
    Def B.H Γ (fun z => E.Ready (t₁ z)) :=
  (view_Locus E k.owner).and (view_Locus E k.digit)

theorem view_shiftTime (E : Exchange B) (k : Seen B Γ t₁) :
    Seen B Γ (fun z => E.shiftTime (t₁ z)) :=
  ⟨view_swapAxis E k.owner,axis_min (view_swapAxis E k.digit) (view_swapAxis E k.owner),
    k.band,k.phase⟩

namespace Exchange.Ready

theorem origin (u : E.Ready U) (h : Origin U) : Origin (E.shiftTime U) :=
  ⟨h.1,u.digit.trans (congrArg _ h.2.1),h.2.2⟩

theorem adjacent (u : E.Ready U) (v : E.Ready V) (h : Adj U V) :
    Adj (E.shiftTime U) (E.shiftTime V) := by
  refine ⟨congrArg E.swapAxis h.1,h.2.imp ?_ id⟩
  rintro ⟨p,b,⟨t,l⟩|⟨t,l⟩⟩
  · exact ⟨p,b,.inl ⟨t,by rw [u.digit,v.digit];exact (u.2.lt v.2).mpr l⟩⟩
  exact ⟨p,b,.inr ⟨t,by rw [u.digit,v.digit,l]⟩⟩

theorem mirrors (v : E.Ready V) (w : E.Ready W) (h : Mirrors U V W) :
    Mirrors (E.shiftTime U) (E.shiftTime V) (E.shiftTime W) :=
  ⟨congrArg E.swapAxis h.1,h.2.1,by rw [v.digit,w.digit,h.2.2.1],h.2.2.2⟩

end Exchange.Ready

#print axioms view_shiftTime
end
end YNext.Inside.Language
