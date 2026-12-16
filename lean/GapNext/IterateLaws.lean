import GapNext.IterateFirst

/-! The auxiliary equality laws, extensional substitution and every ordinal bounding instance hold over the ordinary domains. -/
namespace GapStudy.GapNext.Iterate
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling

namespace Ordinary
open Aux Aux.Joint
variable {r : ℕ}
open Ordinal
open scoped Ordinal
noncomputable section

variable {Q : Table r} {p : Aux.F 0 r 3}

theorem law (e : Law p) : (model Q).valid p := by
  intro v
  cases e with
  | nrefl | orefl => rfl
  | nsym | osym => exact Eq.symm
  | ntrans | otrans => exact Eq.trans
  | irrefl => exact lt_irrefl _
  | trans => exact LT.lt.trans
  | trichotomy =>
      rw [F.either_real,F.either_real]
      exact lt_trichotomy _ _
  | later x y h =>
      rw [F.ex_ord]
      obtain ⟨b,l⟩ := later (v.ord x)
      refine ⟨b,?_⟩
      simp only [Aux.Frame.holds,Aux.Frame.atom,update_self,update_of_ne h,model]
      exact l
  | test | below =>
      intro a b
      rw [F.holds_iff]
      simp only [Aux.Frame.holds,Aux.Frame.atom,model] at a b ⊢
      rw [a,b]
  | mem =>
      intro a
      rw [F.holds_iff]
      simp only [Aux.Frame.holds,Aux.Frame.atom,model] at a ⊢
      rw [a]
  | calls j u w a b e =>
      simp only [F.congrCall,Aux.Frame.holds,F.bundle_real,F.holds_iff,Aux.Frame.atom,model]
      intro f g h
      have z : v.num ∘ a.num = v.num ∘ b.num := funext g
      have k : v.ord ∘ a.ord = v.ord ∘ b.ord := funext h
      simp only [Val.arg,e,z,k,comp_apply,f 0]

theorem collection {i j k : ℕ} (ne : j≠k) (e : ¬p.free .ord k) :
    (model Q).valid (F.bound i j k p) := by
  intro v
  simp only [F.bound,Aux.Frame.holds,F.ex_ord,F.holds_both,Aux.Frame.atom,update_self,
    update_of_ne ne.symm]
  intro l
  choose y h using l
  obtain ⟨b,w⟩ := bounded y
  refine ⟨b,fun i' => ⟨y i',w i',?_⟩⟩
  exact (F.skip {v with num:=update v.num i i'} (model Q) ne e _ _).mpr (h i')

#print axioms law
#print axioms collection
end
end Ordinary
end GapStudy.GapNext.Iterate
