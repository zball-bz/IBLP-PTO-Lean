import ZThree.Work

/-! Relativizing the pure first-order language to a selected
scope. This is an inductive interpretation of each fixed formula.
There is no truth predicate over the whole interpretation. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
open OneY.PairPTO.ACA.Second Formula
open OmegaY.PTO.Gap.Thin
variable {M : Model} {D : Basis M} {W : Scope D}
    {ρ : ℕ → Obj D} {p : Formula} {b : Bool} {j : ℕ}

abbrev Member (W : Scope D) := {x // W.has x}

def partRelation (W : Scope D) (_i : ℕ) (x y : Member W) := mem x.val y.val

def Holds (W : Scope D) (ρ : ℕ → Obj D) : Formula → Prop
  | .eq i j => ρ i=ρ j
  | .rel _ i j => mem (ρ i) (ρ j)
  | .neg p => ¬Holds W ρ p
  | .and p q => Holds W ρ p ∧ Holds W ρ q
  | .ex i p => ∃ x, W.has x ∧ Holds W (update ρ i x) p
  | .mem _ _ | .exSet _ _ => False

theorem subtype_read (m : Matrix b p) (σ : ℕ → Member W) (ζ : ℕ → Member W → Prop) :
    p.Real (partRelation W) (fun _ => True) σ ζ ↔ Holds W (Subtype.val ∘ σ) p := by
  induction m generalizing σ with
  | eq i j => exact Subtype.ext_iff
  | mem => rfl
  | neg _ ih => exact not_congr (ih _)
  | both _ _ ih jh => exact and_congr (ih _) (jh _)
  | exists' i _ _ ih =>
    have e (x : Member W) : Subtype.val ∘ update σ i x = update (Subtype.val ∘ σ) i x.val := by
      funext k
      by_cases h : k=i <;> simp [h]
    rw [Formula.Real,Holds]
    constructor
    · rintro ⟨x,h⟩
      exact ⟨_,x.property,by rw [←e]; exact (ih _).mp h⟩
    rintro ⟨x,h,q⟩
    exact ⟨⟨x,h⟩,(ih _).mpr (by rw [e];exact q)⟩
  | bd i j ne _ ih =>
    have e (x : Member W) : Subtype.val ∘ update σ i x = update (Subtype.val ∘ σ) i x.val := by
      funext k
      by_cases h : k=i <;> simp [h]
    simp only [bounded,bel,Formula.Real,Holds,update_self,update_of_ne ne.symm]
    constructor
    · rintro ⟨x,h,q⟩
      exact ⟨_,x.property,h,by rw [←e];exact (ih _).mp q⟩
    rintro ⟨x,h,k,q⟩
    exact ⟨⟨x,h⟩,k,(ih _).mpr (by rw [e];exact q)⟩

theorem bounded_absolute (m : Matrix true p) (h : ∀ i, W.has (ρ i)) :
    Holds W ρ p ↔ Val p ρ := by
  induction m generalizing ρ with
  | eq => rfl
  | mem => rfl
  | neg _ ih => exact not_congr (ih h)
  | both _ _ ih jh => exact and_congr (ih h) (jh h)
  | exists' _ e => cases e
  | @bd q i j ne _ ih =>
    have u (x) (v : mem x (ρ j)) :
        Holds W (update ρ i x) q ↔ Val q (update ρ i x) := by
      refine ih ?_
      intro k
      by_cases e : k=i
      · rw [e,update_self];exact Scope.down (h _) v
      rw [update_of_ne e];exact h _
    simp only [bounded,bel,Holds,Val,Formula.Real,update_self,update_of_ne ne.symm]
    exact exists_congr fun x =>
      ⟨fun ⟨_,v,k⟩ => ⟨v,(u x v).mp k⟩,
       fun ⟨v,k⟩ => ⟨Scope.down (h _) v,v,(u x v).mpr k⟩⟩

inductive FormulaAt : Bool → ℕ → Formula → Prop
  | basic {p : Formula} (a : Matrix true p) (b : Bool) (i : ℕ) : FormulaAt b i p
  | neg {b : Bool} {i : ℕ} {p : Formula} (a : FormulaAt b i p) : FormulaAt (!b) i p.neg
  | both {b : Bool} {i : ℕ} {p q : Formula} (a : FormulaAt b i p) (c : FormulaAt b i q) :
      FormulaAt b i (p.and q)
  | step {b : Bool} {i : ℕ} {p : Formula} (c : Bool) (a : FormulaAt b i p) : FormulaAt c (i+1) p
  | free {i : ℕ} {p : Formula} (k : ℕ) (a : FormulaAt false (i+1) p) :
      FormulaAt false (i+1) (.ex k p)
  | limit {b : Bool} {i : ℕ} {p : Formula} (k l : ℕ) (d : k≠l) (a : FormulaAt b i p) :
      FormulaAt b i (bounded k l p)

theorem FormulaAt.from_levy (h : Levy b j p) : FormulaAt b j p := by
  induction h with
  | base m b i => exact .basic m b i
  | neg _ ih => exact .neg ih
  | both _ _ ih jh => exact .both ih jh
  | shift c _ ih => exact .step c ih
  | ex i _ ih => exact .free i ih

theorem FormulaAt.matrix (h : FormulaAt b j p) : Matrix false p := by
  induction h with
  | basic m =>
    induction m with
    | eq => exact .eq _ _
    | mem => exact .mem _ _
    | neg _ ih => exact .neg ih
    | both _ _ ih jh => exact .both ih jh
    | exists' _ e => cases e
    | bd _ _ n _ ih => exact .bd _ _ n ih
  | neg _ ih => exact .neg ih
  | both _ _ ih jh => exact .both ih jh
  | step _ _ ih => exact ih
  | free _ _ ih => exact .exists' _ rfl ih
  | limit _ _ n _ ih => exact .bd _ _ n ih

#print axioms subtype_read
#print axioms bounded_absolute
end GapStudy.ThreeSort.Local.Obj
