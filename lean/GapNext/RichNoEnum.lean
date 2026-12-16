/-
Adapted from OneYTruth/Gap/AuxNoEnum.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Here ground predicates use
the low language of a three-sorted model with arbitrary family parameters.
-/
import GapNext.RichEnumerate
/-! If the old part contains all the ordinals of the ground universe,
even the additional objects cannot enumerate its height. -/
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
open Thin Reduct
variable (h : LowCA B)

namespace HeadClass
variable (L : HeadClass B A)
theorem double_ground (x y : Obj A) :
    Graph.Double (L.rel) (.inl (SetTree.double x y)) (.inl x) (.inl y) := by
  rintro (z|z)
  · simpa [Mem,rel,V,mem,base] using SetTree.mem_double x y z
  simp [Mem,rel,V,mem,kids]

theorem pair_ground (x y : Obj A) :
    Graph.Pair (L.rel) (.inl (SetTree.pair x y)) (.inl x) (.inl y) :=
  ⟨_,_,L.double_ground _ _,L.double_ground _ _,L.double_ground _ _⟩

include h in
theorem entry_ground (f : U B A) (x y : Obj A) :
    Graph.Entry (L.rel) f (.inl x) (.inl y) ↔ base f (SetTree.pair x y) := by
  constructor
  · rintro ⟨t,e,p⟩
    obtain rfl := Thin.Val.Bounded.pair_unique (L.head h) p (L.pair_ground _ _)
    exact e
  exact fun e => ⟨.inl (SetTree.pair x y),e,L.pair_ground _ _⟩

variable (allOrd : ∀ x, SetTree.Build.Ord x → L.M x)
include allOrd
theorem height_iff (x : Obj A) :
    Mem (L.rel) (.inl x) (L.head h).height ↔ SetTree.Build.Ord x := by
  rw [(L.head h).ordinals]
  change mem (.inl x) L.carrier ∧ Head.Ord (V _ _) (.inl x) ↔ _
  rw [L.old_iff,ord_ground]
  exact and_iff_right_of_imp (allOrd _)

theorem noEnum : ¬∃ f, Graph.Surj (L.rel) f (L.head h).omega (L.head h).height := by
  rintro ⟨f,t⟩
  let p := fun i x => Graph.Entry (L.rel) f (nat B A i) (.inl x)
  have e (x : Obj A) : SetTree.Build.Ord x ↔ ∃ i, p i x := by
    rw [← L.height_iff h allOrd,t.2]
    constructor
    · rintro ⟨z,k⟩
      obtain ⟨i,rfl⟩ := (numbers _).mp (t.1.domain k)
      exact ⟨i,k⟩
    exact fun ⟨i,k⟩ => ⟨_,k⟩
  have test : ∀ {X : Type} {Γ : Ctx B X} {i : X → B.N} {x : X → Obj A},
      Term Γ.num i → Object Γ x → Simple Γ (fun y => p (i y) (x y)) := by
    intro X Γ i x a b
    have u := (Expr.num (Γ:=Γ.old) A a).pair b
    exact (members f u).congr fun y => (L.entry_ground h f _ _).symm
  have single : ∀ {i x y}, p i x → p i y → x = y :=
    fun {_ _ _} a b => Sum.inl.inj (t.1.single a b)
  have down : ∀ {i x y}, p i x → SetTree.mem y x → ∃ j, p j y :=
    fun {_ _ _} a b => (e _).mp (SetTree.Build.member_ord ((e _).mpr ⟨_,a⟩) b)
  exact Enumeration.noOrdinals h (⟨p,test,single,down⟩ : Enumeration B A) e

#print axioms noEnum
end HeadClass
end
end Tower
end GapStudy.GapNext.Rich

