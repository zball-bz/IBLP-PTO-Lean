import GapNext.OffsetResult

/-! Any order proved in the open theory stays well ordered in every represented restriction. This uses downward transfer of admitted number predicates. -/
namespace GapStudy.GapNext.Offset
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling Iterate
variable {d₀ : ℕ} {S : Chain V d₀}


namespace Port
variable (C : Port V)

theorem reads_back (i : ℕ) (x y : Num C.rel) :
    C.inside i x y ↔ C.outside i (C.nums.symm x) (C.nums.symm y) := by
  have e := C.reads i (C.nums.symm x) (C.nums.symm y)
  rwa [C.nums.apply_symm_apply,C.nums.apply_symm_apply] at e

theorem domain_back (d : Option ℕ) (x : Num C.rel) :
    Descent.inside C.inside d x ↔ Descent.inside C.outside d (C.nums.symm x) := by
  cases d with
  | none => rfl
  | some i => exact C.reads_back i x x

theorem lower_real {P : Num C.rel → Prop} (t : Reals C.rel P) : Reals V (P ∘ C.nums) := by
  obtain ⟨x,f,rfl⟩ := t
  exact ⟨x.val,fun y a => f ⟨y,C.down x y a⟩ a,rfl⟩

theorem down_wo (Q : Declared.Order) (h : Bare.Holds C.head Q) : Bare.Holds C.core Q := by
  constructor
  · let D := {x // Descent.inside C.inside Q.dom x}
    let E := {x // Descent.inside C.outside Q.dom x}
    let f : D → E := fun x => ⟨C.nums.symm x.val,(C.domain_back _ _).mp x.property⟩
    have t (x y : D) : C.inside Q.rel x.val y.val ↔ C.outside Q.rel (f x).val (f y).val :=
      C.reads_back _ _ _
    exact { irrefl := fun x a => h.1.irrefl (f x) ((t x x).mp a)
            trans := fun x y z a b => (t x z).mpr (h.1.trans _ _ _ ((t x y).mp a) ((t y z).mp b))
            trichotomous := fun x y a b => Subtype.ext (C.nums.symm.injective
              (congrArg Subtype.val (h.1.trichotomous (f x) (f y) (mt (t x y).mpr a) (mt (t y x).mpr b)))) }
  intro P p g
  have t := h.2 (P ∘ C.nums) (C.lower_real p)
  have s : ∀ x, Descent.inside C.outside Q.dom x → P (C.nums x) := by
    apply t
    intro x e f
    apply g (C.nums x) ((C.placement.agree_dom _ _).mpr e)
    intro y v l
    obtain ⟨y,rfl⟩ := C.nums.surjective y
    exact f y ((C.placement.agree_dom _ _).mp v) ((C.reads _ _ _).mp l)
  intro x b
  obtain ⟨x,rfl⟩ := C.nums.surjective x
  exact s x ((C.placement.agree_dom _ _).mp b)

end Port

namespace Fragment
theorem located (Q : Declared.Order) (d : proves (loose d₀) Q) : Local d₀ [Original.wo Q] := by
  intro X T S _
  have e := (loose_iff_holds _ _).mp d S.M ((one_instance S.M S.num).2.1.mpr S.each)
  refine ⟨[],?_⟩
  intro C f _ p h
  obtain rfl := List.mem_singleton.mp h
  subst S
  exact (valid_wo C.core Q).mpr (C.port.down_wo Q e)

#print axioms located
end Fragment
end GapStudy.GapNext.Offset
