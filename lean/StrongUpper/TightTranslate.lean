/- Adapted from the shared YNext/TightTranslate.lean. This version takes a
common bare head with all positive cuts, without arithmetic truth. -/
import StrongUpper.TightArgs

/-! A bounded local formula on old parameters is a genuine pure
first-order formula in the head. The ambient carrier, its height
and its height-plus-one do not remain as predicates. -/
namespace GapStudy.GapNext.StrongUpper.Inner
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Formula Function Bare Bare.Endpoint EdgeCode
open BoundedDef (up)
open HeadClock.OldDef (renameOld)
open scoped Classical
noncomputable section
variable {B : Scene} {Y Z : Type}
variable {Γ : Set (Y→B.O)} {Δ : Set (Z→B.O)}
variable {P Q : Y→Prop} {f g : Y→B.O} {x y : Y→B.U} {u v w : B.O}


theorem quoted {p : Formula} (m : Matrix true p) (σ : Y→ℕ→B.U)
    (h : ∀ i, Arg B Γ (fun z => σ z i)) :
    Test B Γ (fun z => Sat B.V p (σ z)) := by
  induction m generalizing Y with
  | eq i j => exact (h i).eq (h j)
  | mem i j => exact (h i).mem (h j)
  | neg _ ih => exact (ih σ h).neg
  | both _ _ ih jh => exact (ih σ h).and (jh σ h)
  | exists' _ e => cases e
  | @bd p i j n _ ih =>
    have u : Test B (up Γ id) (fun z => Sat B.V p (Function.update (σ z.1) i z.2.val)) := by
      refine ih _ ?_
      intro k
      by_cases e : k=i
      · subst k;simp only [update_self];exact Arg.here _ _
      simp only [update_of_ne e]
      exact (h k).next
    have v : Test B Γ (fun z => Sat B.V p (Function.update (σ z) i B.H.height)) := by
      refine ih _ ?_
      intro k
      by_cases e : k=i
      · subst k;simp only [update_self];exact Arg.constant .height
      simp only [update_of_ne e];exact h k
    exact ((h j).bounded (P:=fun z b => Sat B.V p (Function.update (σ z) i b)) u v).congr
      fun z => by simp only [Sat,Thin.bounded,bel,Real,Mem,update_self,update_of_ne n.symm]

def outer (Γ : Set (Y→B.O)) := Set.image (fun f => Clock.slot B ∘ f) Γ

theorem relative {Γ' : Set (Y→B.U)} (h : Local.Def B.H Γ' P)
    (v : ∀ u, u∈Γ' → Arg B Γ u) : Test B Γ P := by
  obtain ⟨φ,m,σ,t,e⟩ := h
  refine (quoted m (fun z i => σ i z) ?_).congr e
  intro i
  rcases t i with d|⟨a,k,q⟩
  · exact v _ d
  exact .inr ⟨a,k,funext q⟩

theorem inside (p : Local.Def B.H (outer Γ) P) : Test B Γ P := by
  apply relative p
  rintro _ ⟨f,h,rfl⟩
  exact Arg.old (.inl h)

theorem Test.external (p : Test B Γ P) : Local.Def B.H (outer Γ) P := by
  obtain ⟨φ,m,σ,t,e⟩ := p
  refine (Local.Def.head B.H m σ ?_).congr e
  intro i
  rcases t i with h|⟨v,d⟩
  · exact .inl ⟨_,h,rfl⟩
  exact .inr ⟨_,.old v.property,fun z => congrArg Subtype.val (d z)⟩

#print axioms quoted
#print axioms inside
#print axioms Test.external
end
end GapStudy.GapNext.StrongUpper.Inner
