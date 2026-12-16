import GapNext.OffsetSmall

/-! Every restricted carrier has the finite assignment operations. No use of collection in the ambient open model is required. -/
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

namespace Region
variable (C : Region V d₀)
open Tables GapStudy.Window

theorem algebra : Algebra C.rel := by
  let H := C.core
  have P := C.products
  refine ⟨fun x y => ⟨_,(HeadBackground.base H).pair_spec x y⟩,crossing P,?_,?_,?_,?_,
    fun a b f g => filter H a b f g Eq (fun x y => Def.eq x y),
    fun a b f g => filter H a b f g (Mem C.rel) (fun x y => Def.mem x y),?_,?_,?_,C.envelope⟩
  · intro a b
    obtain ⟨f,r⟩ := Window.graph H P a b (R:=fun x y => y=x) (fun x y => Def.eq y x)
    exact ⟨f,fun _ p _ q => (r _ _).trans ((and_iff_right p).trans (and_iff_right q))⟩
  · intro a b c
    obtain ⟨f,r⟩ := Window.graph H P a b (R:=fun _ y => y=c) (fun _ y => Def.eq y (.const _))
    exact ⟨f,fun _ p _ q => (r _ _).trans ((and_iff_right p).trans (and_iff_right q))⟩
  · intro a b f
    exact pushed H P a b (fun x _ t => Graph.Entry C.rel f x t)
      (fun x _ t => Def.entry (.const f) x t)
  · intro a b
    exact pushed H P a b (fun _ y t => t=y) (fun _ y t => Def.eq t y)
  · intro a b f
    exact Window.cut_set H (exists_mem (Term.const b)
      (Def.entry (.const f) (ident.fst id) (Term.snd _ id))) a
  · exact fun a b => Window.cut_set H (Def.neg (Def.mem ident (.const b))) a
  exact fun a b => Window.cut_set H (Def.mem ident (.const b)) a




theorem clean (e : Clean.rel V=V) : Clean.rel C.rel=C.rel := by
  funext i x y
  exact congrFun (congrFun (congrFun e i) x.val) y.val

#print axioms algebra
end Region
end GapStudy.GapNext.Offset
