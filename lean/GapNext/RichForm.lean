/-
Adapted from OneYTruth/Gap/AuxFormClass.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Here ground predicates use
the low language of a three-sorted model with arbitrary family parameters.
-/
import GapNext.RichTower
/-! Formation and regularity in the finite class extension. -/
namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
    {A : SetTree.Arithmetic B.pred (Arithmetic.Reals B)} {P Q : X → Prop}

namespace Tower
open SetTree (Obj Expr)
open Aux.Tower (Tree)

open scoped Classical
noncomputable section

theorem make {P : U B A → Prop}
    (d : Class (B:=B) (A:=A) (fun z => P (.inl z)))
    (f : {z : Extra B A | P (.inr z)}.Finite) :
    ∃ y, ∀ z, mem z y ↔ P z := by
  let p := {z : Obj A | P (.inl z)}
  let s := (f.toFinset.image Subtype.val)
  have e (x : Tree (Obj A)) : x ∈ s.toList ↔ ∃ t : Extra B A, P (.inr t) ∧ t.val = x := by
    simp [s]
  by_cases a : s.toList = [] ∧ ∃ y, ∀ z, SetTree.mem z y ↔ z ∈ p
  · obtain ⟨u,y,l⟩ := a
    refine ⟨.inl y,?_⟩
    rintro (z|z)
    · exact l z
    have n : ¬P (.inr z) := fun h => List.not_mem_nil ((u ▸ (e _).mpr ⟨z,h,rfl⟩))
    exact iff_of_false id n
  let x := Tree.node p s.toList
  have ok : OK (B:=B) x := by
    refine .step _ ⟨d,?_,fun h t => a ⟨h,t⟩⟩ ?_
    · simp [x,Tree.kids]
    intro z k
    obtain ⟨t,_,rfl⟩ := (e z).mp k
    exact t.property
  refine ⟨.inr ⟨x,ok⟩,?_⟩
  rintro (z|z)
  · rfl
  refine (e z.val).trans ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨w,h,k⟩
  exact (show w = z from Subtype.ext k) ▸ h

theorem classObj {P : Obj A → Prop} (d : Class (B:=B) P) :
    ∃ y : U B A, ∀ z, mem z y ↔ ∃ w, P w ∧ z = .inl w := by
  apply make
  · intro X Γ f v
    exact (d v).congr fun _ => by simp
  simp

variable (h : LowCA B)


theorem members (x : U B A) : Class (B:=B) (base x) := by
  cases x with
  | inl x =>
    intro X Γ f t
    exact Simple.of_old (t.mem (Expr.const _ x))
  | inr x => exact (normal x).1

include h in
theorem regular (x : U B A) (n : ∃ z, mem z x) :
    ∃ z, mem z x ∧ ∀ w, mem w z → ¬mem w x := by
  by_cases l : ∃ z, z ∈ base x
  · obtain ⟨z,m⟩ := l
    have d : Class (B:=B) (fun z => z ∉ base x) := fun v => (members x v).neg
    by_contra p
    refine Class.induct h (P:=fun z => z ∉ base x) d ?_ z m
    intro y ih b
    apply p
    refine ⟨.inl y,b,?_⟩
    intro w t
    obtain ⟨u,k,rfl⟩ := (pure _ _).mp t
    exact ih _ k
  have ne : (kids x).Nonempty := by
    obtain ⟨y,a⟩ := n
    cases y with
    | inl z => exact (l ⟨_,a⟩).elim
    | inr y => exact ⟨y,a⟩
  obtain ⟨y,b,a⟩ := Set.Finite.exists_minimalFor (fun z : Extra B A => sizeOf z.val) (kids x) (finite x) ne
  refine ⟨.inr y,b,?_⟩
  rintro (z|z) m t
  · exact l ⟨_,t⟩
  have k : sizeOf z.val < sizeOf y.val := Aux.Tower.Tree.smaller m
  exact k.not_ge (a t k.le)

#print axioms make
#print axioms regular
end
end Tower
end GapStudy.GapNext.Rich

