import ThreeSort.Primitive
import OneYTruth.Gap.SetTreeHCModel
import OneYTruth.Gap.SetTreeDichotomy

/-!
# Reading the full lower arithmetic of a three-sorted Henkin model

A low formula need not mention the family sort. Moving a named number
into the input slot of a comprehension predicate realizes every
second-order comprehension instance, with its actual free parameters.
-/
namespace GapStudy.ThreeSort.Inner
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.SetTree
open GapStudy.ThreeSort.Arithmetic
open Formula Function
variable {M : Model} {r : ℕ}

def Truth (M : Model) :=
  ∀ p, numberTruth p → Valid M.pred (Reals M) p

theorem raw_image (M : Model) (h : LowRealCA M) (p : Formula) (x : ℕ)
    (σ : ℕ → M.N) (η : ℕ → M.N → Prop) (u : ∀ j, Reals M (η j)) :
    Reals M (fun n => p.Real M.pred (Reals M) (update σ x n) η) := by
  obtain ⟨a⟩ := M.fam
  obtain ⟨v,e⟩ := Classical.axiomOfChoice (show ∀ i, ∃ w, setOfReal M w = η i from u)
  let ρ : Env M := ⟨σ,v,fun _ => a⟩
  obtain ⟨b,d⟩ := h (embed p (shift id x) id) ρ
  refine ⟨b,funext fun n => propext ((d n).trans ?_)⟩
  have l := embed_eval p (shift id x) id (ρ.bind .num n)
  have eq : setOfReal M ∘ v = η := funext e
  simp only [Env.bind,ρ,shifting,eq,Function.comp_id] at l
  exact l

theorem lower_full (h : LowRealCA M) : SetTree.Full M.pred (Reals M) := by
  intro p x X free σ η u
  let A := fun n => p.Real M.pred (Reals M) (update σ x n) η
  refine ⟨A,raw_image M h p x σ η u,?_⟩
  rw [real_all]
  intro n
  simp only [Real,real_imp,update_self,real_updateSet free]
  exact ⟨id,id⟩

theorem lift_old (m : Numeric M) (t : LevelCA M r) :
    Nonempty (SetTree.Arithmetic M.pred (Reals M)) := by
  letI := M.num
  exact arithmetic m (lower_full (both_outputs.mp t).1)

theorem old_places (m : Numeric M) (t : LevelCA M r) :
    ∃ b : Readback.Background M.N, (∀ P, b.represents P ↔ Reals M P) ∧
      Injective b.num ∧ ∀ i j, b.mem (b.num i) (b.num j) ↔ M.pred lessIndex i j := by
  letI := M.num
  exact exists_background m (lower_full (both_outputs.mp t).1)

open Build Build.Relative

theorem head_laws (m : Numeric M) (t : LevelCA M r) :
    ∃ A : SetTree.Arithmetic M.pred (Reals M),
      Thin.Head.Model (Build.Restrict (@HC _ M.pred (Reals M) A)) ∧
      (Tall A ∨ ∃ a : Obj A, First a) := by
  obtain ⟨A⟩ := lift_old m t
  exact ⟨A,head A,dichotomy A⟩

#print axioms raw_image
#print axioms lower_full
#print axioms lift_old
#print axioms old_places
#print axioms head_laws
end GapStudy.ThreeSort.Inner
