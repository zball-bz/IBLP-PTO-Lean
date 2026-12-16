import GapNext.OffsetFragment

/-! Recover the old head either from downward closure of the outer graph conditions or from a two-block certificate. -/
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

theorem old_base [Nonempty U] (e : Satisfies V shared) : Head.Model (part V) := by
  have t := real_alt.mp
    (e (alt Tables.Syntax.collectAx Narrow.proof) (by simp [shared]) (fun _ => Classical.arbitrary U) (fun _ _ => False) (fun _ => trivial))
  rcases t with u|u
  · obtain ⟨b,B⟩ := head_marker e
    have C := Tables.Syntax.collect_real.mp u
    have r : Satisfies (part V) root := by
      intro p t
      have h : inside p ∈ root.map inside := List.mem_map_of_mem t
      exact (inside_iff (root_basic (small:=false) t).first (old_objects e)).mp
        (e _ (by simp only [shared,List.mem_append,h];tauto))
    refine ⟨r _ (by simp [root]),r _ (by simp [root]),r _ (by simp [root]),
      r _ (by simp [root]),r _ (by simp [root]),r _ (by simp [root]),?_,?_⟩
    · exact fun _ h _ => B.separate (ready e) C h
    exact fun _ h _ _ => B.replace (ready e) C h
  obtain ⟨_,h⟩ := (Narrow.proof_real (old_objects e)).mp u
  exact Narrow.head (old_objects e) h

theorem base [Nonempty U] (e : Satisfies V shared) {p : Formula}
    (m : Base p) : Valid V (fun _ => True) p := by
  have a : Satisfies V other := fun _ h => e _ (by simp only [shared,List.mem_append,h];tauto)
  have b : Satisfies V markers := fun _ h => e _ (by simp only [shared,List.mem_append,h];tauto)
  cases m with
  | outerBase q =>
    cases q with
    | basic h => exact basic e h
    | head h => exact (inside_iff h.first (old_objects e)).mpr (Head.model_iff.mpr (old_base e) _ h)
    | _ => exact b _ (by simp [markers])
  | _ => exact a _ (by simp [other])

def theory (L : List Formula) : Set Formula := {p | Base p ∨ p∈L}

def spec (L : List Formula) (q : ∀ p∈L, Formula.firstOrder p) : Spec where
  list := shared ++ L
  pure := fun p h => (List.mem_append.mp h).elim (pure _) (q _)
  theory := theory L
  read := by
    intro X V _ e
    have a : Satisfies V shared := fun _ h => e _ (List.mem_append.mpr (.inl h))
    obtain ⟨M⟩ := base_iff.mp (fun _ h => base a h)
    exact ⟨⟨M.toHeadData⟩,fun _ h => h.elim (base a) (fun w => e _ (List.mem_append.mpr (.inr w)))⟩

#print axioms spec
end Fragment
end GapStudy.GapNext.Offset
