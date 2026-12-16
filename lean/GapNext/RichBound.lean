/-
Adapted from OneYTruth/Gap/AuxClassBound.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Here ground predicates use
the low language of a three-sorted model with arbitrary family parameters.
-/
import GapNext.RichForm
/-! A parameter is a varying ground object or a fixed additional
object. Splitting a bounded quantifier into these two cases gives
a formula in the expanded auxiliary language. -/
namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
    {A : SetTree.Arithmetic B.pred (Arithmetic.Reals B)} {P Q : X → Prop}

namespace Tower
open SetTree (Obj Expr)

open scoped Classical
noncomputable section

variable {Γ : Ctx B X} {Δ : Ctx B Y} {π : Y → X}
  {u v : X → U B A}

def Known (Γ : Ctx B X) (u : X → U B A) :=
  (∃ z, Object Γ z ∧ u = Sum.inl ∘ z) ∨ ∃ t, u = fun _ => Sum.inr t

theorem Known.const (Γ : Ctx B X) (x : U B A) : Known Γ (fun _ => x) := by
  cases x with
  | inl z => exact .inl ⟨_,Expr.const _ z,rfl⟩
  | inr t => exact .inr ⟨t,rfl⟩

theorem Known.comp (p : Known Γ u) (m : Map Δ Γ π) : Known Δ (u ∘ π) := by
  rcases p with ⟨z,d,rfl⟩|⟨t,rfl⟩
  · exact .inl ⟨_,d.comp (map_old m),rfl⟩
  exact .inr ⟨t,rfl⟩

theorem constant (P : Prop) : Simple Γ (fun _ => P) := by
  by_cases p : P
  · exact (Simple.top Γ).congr fun _ => by simp [p]
  exact (Simple.bot Γ).congr fun _ => by simp [p]

theorem someFin {T : Type} {s : Set T} (d : s.Finite) {Q : X → T → Prop}
    (p : ∀ t ∈ s, Simple Γ (fun x => Q x t)) :
    Simple Γ (fun x => ∃ t ∈ s, Q x t) := by
  induction s, d using Set.Finite.induction_on with
  | empty => exact (constant False).congr fun _ => by simp
  | @insert a s _ _ ih =>
    refine ((p a (by simp)).or (ih (fun t b => p t (by simp [b])))).congr fun _ => ?_
    simp



theorem Known.eq (a : Known Γ u) (b : Known Γ v) :
    Simple Γ (fun x => u x = v x) := by
  rcases a with ⟨z,d,rfl⟩|⟨t,rfl⟩ <;> rcases b with ⟨w,g,rfl⟩|⟨s,rfl⟩
  · exact (Simple.of_old (d.eq g)).congr fun _ => by simp
  · exact (constant False).congr fun _ => by simp
  · exact (constant False).congr fun _ => by simp
  exact constant _

theorem Known.mem (a : Known Γ u) (b : Known Γ v) :
    Simple Γ (fun x => Tower.mem (u x) (v x)) := by
  rcases a with ⟨z,d,rfl⟩|⟨t,rfl⟩ <;> rcases b with ⟨w,g,rfl⟩|⟨s,rfl⟩
  · exact Simple.of_old (d.mem g)
  · exact (normal s).1 d
  · exact constant False
  exact constant _

theorem Known.bounded (a : Known Γ u) {Q : X → U B A → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx B Y} (π : Y → X), Map Δ Γ π →
      ∀ z : Y → U B A, Known Δ z → Simple Δ (fun y => Q (π y) (z y))) :
    Simple Γ (fun x => ∃ z, Tower.mem z (u x) ∧ Q x z) := by
  have r : Simple Γ (fun x => ∃ z, Tower.mem (.inl z) (u x) ∧ Q x (.inl z)) := by
    refine exObj ?_
    intro Y Δ π m z k
    have b : Known Δ (Sum.inl ∘ z : Y → U B A) := .inl ⟨_,k,rfl⟩
    exact (Known.mem b (a.comp m)).and (p _ m _ b)
  rcases a with ⟨z,d,rfl⟩|⟨t,rfl⟩
  · exact r.congr fun _ => ⟨fun ⟨x,l,k⟩ => ⟨_,l,k⟩,by
      rintro ⟨x|x,l,k⟩
      · exact ⟨_,l,k⟩
      exact False.elim l⟩
  have w : Simple Γ (fun x => ∃ z ∈ kids (.inr t), Q x (.inr z)) := by
    apply someFin (finite _)
    intro z _
    exact p id ⟨fun a => a,fun a => a,fun a => a⟩ _ (Known.const Γ (.inr z))
  refine (r.or w).congr fun _ => ⟨?_,?_⟩
  · rintro (⟨x,l,k⟩|⟨x,l,k⟩)
    · exact ⟨.inl _,l,k⟩
    exact ⟨.inr _,l,k⟩
  rintro ⟨x|x,l,k⟩
  · exact .inl ⟨_,l,k⟩
  exact .inr ⟨_,l,k⟩

#print axioms Known.bounded
end
end Tower
end GapStudy.GapNext.Rich

