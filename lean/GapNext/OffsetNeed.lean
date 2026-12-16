import GapNext.OffsetReadDef

/-! Coding the single-step witness condition. This is an external finite conjunction over the subformulas of the fixed problem. -/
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


open Checker
variable (S : Schema) (R : Raw C.outside)
  {f' : X → C.Obj} {i' : X → Num V}

include C in
theorem all_nodes {P : X → Formula → Prop}
    (g : ∀ p∈S.nodes, Def V Γ (fun v => P v p)) :
    Def V Γ (fun v => ∀ p∈S.nodes, P v p) := by
  let J := {p // p∈S.nodes.toFinset}
  have t : Def V Γ (fun v => ∀ p : J, P v p.val) :=
    Def.finite C.carrier (fun p => g p.val (List.mem_toFinset.mp p.property))
  exact t.congr fun _ => ⟨fun h _ k => h ⟨_,List.mem_toFinset.mpr k⟩,
    fun h p => h _ (List.mem_toFinset.mp p.property)⟩

include C in
theorem some_node {P : X → Formula → Prop}
    (g : ∀ p∈S.nodes, Def V Γ (fun v => P v p)) :
    Def V Γ (fun v => ∃ p∈S.nodes, P v p) :=
  (C.all_nodes S (P:=fun v p => ¬P v p) (fun p e => (g p e).neg)).neg.congr (fun _ => by simp)

theorem need (f : Term Γ (fun x => (f' x).val)) (i : Term Γ (fun x => (i' x).val)) :
    Def V Γ (fun v => Need S R C.view C.digits (C.lookup (f' v)) (i' v)
      (C.lookup (f' v) (i' v))) := by
  refine Def.and (C.every ?_) (C.all_nodes S ?_)
  · intro Y Δ π m j u
    have a : C.Index Δ j := Eval.number _ u
    have b : C.Index Δ (i' ∘ π) := Eval.number _ (m.term i)
    exact (Eval.num_eq (H:=C.head) (C.numer_calc R a) b).imp
      (C.equal (C.digit a) (C.read_def (m.term f) b))
  intro p e
  refine C.every ?_
  intro Y Δ π m j u
  have a : C.Index Δ j := Eval.number _ u
  have b : C.Index Δ (i' ∘ π) := Eval.number _ (m.term i)
  have t : ∀ k, C.Elem Δ (fun v => C.lookup (f' (π v)) (coord R (j v) k)) :=
    fun _ => C.read_def (m.term f) (C.coord_calc R a _)
  exact (Eval.num_eq (H:=C.head) (C.fresh_calc R S p a) b).imp
    (C.picks (σ:=fun v => C.lookup (f' (π v)) ∘ coord R (j v)) t
      (C.read_def (m.term f) b) _ (S.closed _ e).1)

theorem enough (f : Term Γ (fun x => (f' x).val)) (i : Term Γ (fun x => (i' x).val)) :
    Def V Γ (fun v => Enough S R C.view C.digits (C.lookup (f' v)) (i' v)) := by
  refine C.every ?_
  intro Y Δ π m j u
  exact (Joint.tests C.head lessIndex u (m.term i)).imp (C.need S R (m.term f) u)

#print axioms need
end Port
end GapStudy.GapNext.Offset
