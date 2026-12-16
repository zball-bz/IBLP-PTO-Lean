import GapNext.IterateLaws

/-! Full real comprehension and ordinary number induction for any choice of the stage relation. -/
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

variable {Q R : Table r}

theorem normal (Q : Table r) : Normal (model Q) := by
  refine ⟨?_,fun _ _ => Iff.rfl⟩
  intro p e
  change BaseAx p at e
  cases e with
  | law l => exact law l
  | arithmetic h =>
    apply ((model Q).valid_numbers (fun _ _ => Iff.rfl) _).mpr
    intro σ η _
    exact (Formula.forget_real _ h.1 standard _ (fun _ => False) σ η).mpr (h.2 _)
  | natInd =>
    apply ((model Q).valid_numbers (fun _ _ => Iff.rfl) _).mpr
    apply induction_valid
    change Induct _ (standard lessIndex)
    rw [standard_less]
    exact fun P _ f n => Nat.strong_induction_on n f
  | comprehension x X p f =>
    intro v
    rw [F.compre,F.ex_set]
    let A := fun n => (model Q).holds {v with num:=update v.num x n} p
    refine ⟨A,fun a => ?_⟩
    rw [F.holds_iff]
    have t := F.fresh_set (model Q) {v with num:=update v.num x a} A f
    simp only [Aux.Frame.holds,Aux.Frame.atom,update_self]
    exact t.symm

abbrev Earlier (j : Fin r) (a : Ord) (z : Key r) :=
  z.1<j ∨ z.1=j ∧ z.2<a

theorem old (i : Fin r) (t : Keys 0 Ord) (e : ∀ z, Earlier i (t 0) z → Q z=R z)
    (v : Val ℕ Real Ord) (p : Aux.F 0 r 3)
    (f : Continuations.earlierSymbols i p.shape) :
    ((model Q).mask i t).holds v p ↔ ((model R).mask i t).holds v p := by
  induction p generalizing v with
  | imp p q u w => exact imp_congr (u v f.1) (w v f.2)
  | all s x p ih =>
    cases s <;> rw [Aux.Frame.holds,Aux.Frame.holds] <;> exact forall_congr' fun _ => ih _ f
  | atom p =>
    cases p <;> try rfl
    case call j u a =>
      have l : j ≤ i := f
      have q : ((model Q).legal (v.ord ∘ u) ∧ (model Q).earlier (v.ord ∘ u) t) =
          ((model R).legal (v.ord ∘ u) ∧ (model R).earlier (v.ord ∘ u) t) := rfl
      simp only [Aux.Frame.holds,Aux.Frame.atom,Aux.Frame.mask,q]
      rcases l.lt_or_eq with s|rfl
      · rw [if_neg s.ne,if_neg s.ne]
        exact iff_of_eq (congrFun (e (j,v.ord (u 0)) (.inl s)) (v.arg a))
      rw [if_pos rfl,if_pos rfl]
      apply and_congr_right
      rintro ⟨_,k,_,l⟩
      have b : k=0 := by omega
      subst k
      exact iff_of_eq (congrFun (e (j,v.ord (u 0)) (.inr ⟨rfl,l⟩)) (v.arg a))

#print axioms old
end
end Ordinary
end GapStudy.GapNext.Iterate
