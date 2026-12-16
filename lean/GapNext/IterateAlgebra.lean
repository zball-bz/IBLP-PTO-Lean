import GapNext.IterateCarrier

/-! Products and a common transitive envelope for assignments on a finite open cut of arbitrary length. -/
namespace GapStudy.GapNext.Iterate
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling

namespace Outer
open Tables GapStudy.Window

theorem envelope (M : Ground V) {R : U} (L : Exhaust M.toHeadData R) (x y : U) :
    ∃ b, Head.Trans V b ∧ Mem V x b ∧ Mem V y b := by
  obtain ⟨a,h⟩ := (HeadBackground.base M.toHeadData).double x y
  obtain ⟨i,g,d,r,l⟩ := L.vl a
  rw [Truth.local_exact] at r
  obtain ⟨_,q⟩ := family M.toHeadData r
  obtain ⟨_,_,k⟩ := r.2.2.2.2
  have t : Head.Trans V d := by
    rw [q.unique k]
    exact q.trans M.toHeadData _ (.inr rfl)
  exact ⟨d,t,t _ l _ ((h _).mpr (.inl rfl)),t _ l _ ((h _).mpr (.inr rfl))⟩


theorem algebra (M : Ground V) {R : U} (L : Exhaust M.toHeadData R) (P : Products V) : Algebra V := by
  let H := M.toHeadData
  letI : Nonempty U := ⟨M.omega⟩
  refine ⟨fun x y => ⟨_,(HeadBackground.base H).pair_spec x y⟩,crossing P,?_,?_,?_,?_,
    fun a b f g => filter H a b f g Eq (fun x y => Def.eq x y),
    fun a b f g => filter H a b f g (Mem V) (fun x y => Def.mem x y),?_,?_,?_,envelope M L⟩
  · intro a b
    obtain ⟨f,r⟩ := Window.graph H P a b (R:=fun x y => y=x) (fun x y => Def.eq y x)
    exact ⟨f,fun _ p _ q => (r _ _).trans ((and_iff_right p).trans (and_iff_right q))⟩
  · intro a b c
    obtain ⟨f,r⟩ := Window.graph H P a b (R:=fun _ y => y=c) (fun _ y => Def.eq y (.const _))
    exact ⟨f,fun _ p _ q => (r _ _).trans ((and_iff_right p).trans (and_iff_right q))⟩
  · intro a b f
    exact pushed H P a b (fun x _ t => Graph.Entry V f x t)
      (fun x _ t => Def.entry (.const f) x t)
  · intro a b
    exact pushed H P a b (fun _ y t => t=y) (fun _ y t => Def.eq t y)
  · intro a b f
    exact Window.cut_set H (exists_mem (Term.const b)
      (Def.entry (.const f) (ident.fst id) (Term.snd _ id))) a
  · exact fun a b => Window.cut_set H (Def.neg (Def.mem ident (.const b))) a
  exact fun a b => Window.cut_set H (Def.mem ident (.const b)) a


#print axioms algebra
end Outer
end GapStudy.GapNext.Iterate
