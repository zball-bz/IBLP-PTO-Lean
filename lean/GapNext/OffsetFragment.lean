import GapNext.OffsetAlgebra

/-! Given a finite list of extra axioms, add a common finite list strong enough to check all outer bounded and old unbounded schemes. -/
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

namespace Fragment
open Tables

def shared := root ++ root.map inside ++ markers ++ other ++
  [Tables.Syntax.finiteAx,alt Tables.Syntax.collectAx Narrow.proof]

theorem pure (p : Formula) (h : p∈shared) : p.firstOrder := by
  simp only [shared,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (((a|⟨u,_,rfl⟩)|a)|a)|rfl|rfl
  · exact (root_basic (small:=true) a).first
  · exact inside_first u
  · exact (marked a).first
  · exact (others a).first
  · exact Tables.Syntax.algebra_first
  exact ⟨Tables.Syntax.first_collect,Narrow.proof_first⟩

variable [Nonempty U] (e : Satisfies V shared)
include e

theorem old_objects : Nonempty (Old V) := by
  have m : Satisfies V markers := fun _ h => e _ (by simp only [shared,List.mem_append,h];tauto)
  let u := Classical.arbitrary U
  let sets := fun _ : ℕ => fun _ : U => False
  obtain ⟨w,t⟩ := (Head.name_real 7).mp (m _ (by simp [markers]) (fun _ => u) sets (fun _ => trivial))
  exact ⟨w,(Head.shared_real.mp (m _ (by simp [markers]) (fun _ => w)
    sets (fun _ => trivial))) ((t w).mpr rfl)⟩

theorem ready : Algebra V := Tables.Syntax.finite_real.mp
  (e _ (by simp [shared]) (fun _ => Classical.arbitrary U) (fun _ _ => False) (fun _ => trivial))

theorem basic {p : Formula} (m : Basic true p) : Valid V (fun _ => True) p := by
  have r : Satisfies V root := fun _ h => e _ (by simp only [shared,List.mem_append,h];tauto)
  cases m with
  | sep m h => exact fun σ ζ _ => (real_select h).mpr ((ready e).separate m σ ζ)
  | _ => exact r _ (by simp [root])

theorem head_marker : ∃ b, HeadAt V b := by
  have m : Satisfies V markers := fun _ h => e _ (by simp only [shared,List.mem_append,h];tauto)
  let u := Classical.arbitrary U
  let env := fun _ : ℕ => u
  let sets := fun _ : ℕ => fun _ : U => False
  obtain ⟨b,w⟩ := (Head.name_real 3).mp (m _ (by simp [markers]) env sets (fun _ => trivial))
  have g := (w b).mpr rfl
  refine ⟨b,g,?_,(Head.head_real.mp (m _ (by simp [markers]) (fun _ => b) sets (fun _ => trivial))) g⟩
  intro x
  have h := Head.dom_real.mp
    (m _ (by simp [markers]) (update (fun _ => b) 1 x) sets (fun _ => trivial))
  simpa using h g

#print axioms head_marker
end Fragment
end GapStudy.GapNext.Offset
