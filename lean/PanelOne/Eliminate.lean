import PanelOne.Single
import ZThree.GoodPrefix

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

open IBLP IBLP.WF030 History Encodable
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem zero_row (A : World) : ∀ x r i, pivot A r=0 →
    act A (append A x r) i=normalize A x := by
  apply Arith.transfer (P:=fun A => ∀ x r i, pivot A r=0 →
    act A (append A x r) i=normalize A x)
  · route_form
  intro x r i h
  rw [pivot,eval_lift] at h
  rw [act_std,append_std,diagram_encode,norm_std,op,if_pos (Or.inr (by rw [lastLine];exact h)),
    List.dropLast_concat]

theorem full_size (A : World) : ∀ k, normalize A (Q A k)=Q A k := by
  apply Arith.transfer (P:=fun A => ∀ k, normalize A (Q A k)=Q A k)
  · route_form
  intro k;rw [norm_std,Q_std,diagram_encode]


theorem previous_full (A : World) (s r : A.N) (h : Live A s)
    (t : ∀ n, ∃ v, Previous A s r n v) :
    ∀ i, ∃ v n j, Previous A s r n v ∧ act A (append A (raw A s) r) i=take A (raw A v) j := by
  intro i
  obtain ⟨n,j,e⟩ := one_of_blocks _ s r i
  obtain ⟨v,u⟩ := t n
  exact ⟨v,n,j,u,by rw [u.table h,e]⟩

abbrev Positive (A : World) (x : A.N) := 0<x
theorem Positive_def {Γ : Context} {x : Value Γ} (a : Term Γ x) :
    Def Γ (fun A w => Positive A (x A w)) := lt_def zero_def a
theorem positive_or_zero (A : World) (x : A.N) : x=0 ∨ Positive A x :=
  (zero_bound A x).eq_or_lt.imp_left Eq.symm

#print axioms previous_full

end
end GapStudy.ThreeSort.Local.Arith.Moves
namespace GapStudy.ThreeSort.Local.Obj.Arena
open Arith Arith.Moves
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
  {r : ℕ} (E : Arena W K r)

theorem rows {s x : M.N} (h : Live E.A s)
    (all : ∀ n, ∃ t, Previous E.A s x n t ∧ E.good (raw E.A t)) :
    E.good (append E.A (raw E.A s) x) := by
  apply E.rule_all
  intro i
  obtain ⟨n,j,u⟩ := one_of_blocks E.A s x i
  obtain ⟨t,v,g⟩ := all n
  rw [u,←v.table h]
  exact E.take (v.live h).2.2.canonical g j

theorem single {s x : M.N} (h : Live E.A s) (g : E.good (raw E.A s))
    (all : Moves.Positive E.A (pivot E.A x) → ∀ n, ∃ t, Previous E.A s x n t ∧ E.good (raw E.A t)) :
    E.good (append E.A (raw E.A s) x) := by
  rcases positive_or_zero E.A (pivot E.A x) with e|l
  · apply E.rule_all
    intro i
    rw [zero_row E.A _ _ _ e,h.2.2.canonical];exact g
  exact E.rows h (all l)

#print axioms single
end GapStudy.ThreeSort.Local.Obj.Arena


