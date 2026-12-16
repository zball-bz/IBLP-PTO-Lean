import GapNext.FiniteList

/-! Exact model equivalence of the finite list and the named two-block height theory. This is stronger than agreement of the well-ordering consequences. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Tables
variable [Nonempty U] (e : Satisfies V finiteBase)
include e

omit [Nonempty U] in
theorem markers_hold : Satisfies V markers := by
  intro p t
  exact e _ (by simp only [finiteBase,List.mem_append,t];tauto)

theorem head : ∃ b, HeadAt V b := by
  let u := Classical.arbitrary U
  let env := fun _ : ℕ => u
  let sets := fun _ : ℕ => fun _ : U => False
  obtain ⟨b,w⟩ := (Head.name_real 3).mp (markers_hold e _
    (by simp [markers]) env sets (fun _ => trivial))
  have g := (w b).mpr rfl
  refine ⟨b,g,?_,(Head.head_real.mp
    (markers_hold e _ (by simp [markers]) (fun _ => b) sets (fun _ => trivial))) g⟩
  intro x
  have h := Head.dom_real.mp
    (markers_hold e _ (by simp [markers]) (update (fun _ => b) 1 x) sets (fun _ => trivial))
  simpa using h g

theorem nonempty : Nonempty (Old V) := by
  let u := Classical.arbitrary U
  let sets := fun _ : ℕ => fun _ : U => False
  obtain ⟨w,t⟩ := (Head.name_real 7).mp (markers_hold e _
    (by simp [markers]) (fun _ => u) sets (fun _ => trivial))
  exact ⟨w,(Head.shared_real.mp (markers_hold e _ (by simp [markers]) (fun _ => w)
    sets (fun _ => trivial))) ((t w).mpr rfl)⟩

theorem data : Algebra V ∧ Collect V := by
  let u := Classical.arbitrary U
  let sets := fun _ : ℕ => fun _ : U => False
  exact ⟨Syntax.finite_real.mp (e _ (by simp [finiteBase]) (fun _ => u) sets (fun _ => trivial)),
    Syntax.collect_real.mp (e _ (by simp [finiteBase]) (fun _ => u) sets (fun _ => trivial))⟩

theorem basic {p : Formula} (m : Basic true p) : Valid V (fun _ => True) p := by
  have r : Satisfies V root := by
    intro p t
    exact e _ (by simp only [finiteBase,List.mem_append,t];tauto)
  cases m with
  | sep m h => exact fun σ ζ _ => (real_select h).mpr ((data e).1.separate m σ ζ)
  | _ => exact r _ (by simp [root])

theorem old_model : Head.Model (part V) := by
  obtain ⟨b,B⟩ := head e
  obtain ⟨A,C⟩ := data e
  have r : Satisfies (part V) root := by
    intro p t
    have h : inside p ∈ root.map inside := List.mem_map_of_mem t
    exact (inside_iff (root_basic (small:=false) t).first (nonempty e)).mp
      (e _ (by simp only [finiteBase,List.mem_append,h];tauto))
  refine ⟨r _ (by simp [root]),r _ (by simp [root]),r _ (by simp [root]),
    r _ (by simp [root]),r _ (by simp [root]),r _ (by simp [root]),?_,?_⟩
  · exact fun _ h _ => B.separate A C h
  exact fun _ h _ _ => B.replace A C h

theorem base {p : Formula} (m : Base p) : Valid V (fun _ => True) p := by
  have a : Satisfies V other := by
    intro p t
    exact e _ (by simp only [finiteBase,List.mem_append,t];tauto)
  cases m with
  | outerBase q =>
    cases q with
    | basic h => exact basic e h
    | head h => exact (inside_iff h.first (nonempty e)).mpr (Head.model_iff.mpr (old_model e) _ h)
    | _ => exact markers_hold e _ (by simp [markers])
  | _ => exact a _ (by simp [other])

theorem to_cut : ∀ φ ∈ RealGap.cut, Valid V (fun _ => True) φ := by
  rintro p (b|rfl)
  · exact base e b
  exact e _ (by simp [finiteBase])

omit e in
theorem exact : Satisfies V finiteBase ↔ ∀ φ ∈ RealGap.cut, Valid V (fun _ => True) φ :=
  ⟨to_cut,of_cut⟩

#print axioms exact
end Tables

def basis : Set Formula := {φ | φ ∈ Tables.finiteBase}
theorem basis_pure {p : Formula} (h : p∈basis) : p.firstOrder := Tables.pure h

theorem basis_exact (p : Formula) :
    Derives (Readback.thin ∅) basis p ↔ Derives (Readback.thin ∅) RealGap.cut p :=
  ⟨Bare.Reglue.transfer (fun _ h => basis_pure h) (fun _ h => RealGap.pure_cut h)
    (fun m => Tables.exact.mpr m),
   Bare.Reglue.transfer (fun _ h => RealGap.pure_cut h) (fun _ h => basis_pure h)
    (fun m => Tables.exact.mp m)⟩

theorem basis_wo (Q : Declared.Order) :
    proves basis Q ↔ ThreeSort.Arithmetic.derives Weak.W Q :=
  (basis_exact _).trans (Weak.exact_cut _).symm

#print axioms basis_exact
#print axioms basis_wo
end GapStudy.GapNext.Ceiling
