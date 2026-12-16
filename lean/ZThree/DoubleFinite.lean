import ZThree.DoubleAssignment
import IBLPHistory.Countable

/-! Compactness in the direction needed for WO conservativity.
A proof from all the double definitions already holds if we can
satisfy one external finite list of ordinary layer requirements.
The relation and domain indices in the conclusion are unchanged. -/
namespace GapStudy.ThreeSort.Double
open Function Tagged OneY.PairPTO.ACA.Second Formula
variable {U : Type} {W : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
    {σ : ℕ → U} {ζ : ℕ → U → Prop} {h : Sorted W}
    {s : Slots} {ρ : Env (model h)} {j n d r : ℕ} {g t : Option ℕ}
    {k : Kind} {p q : Front}
open OneY.PairPTO.Calibration Arithmetic OmegaY.PTO.Gap
variable {Q : Declared.Order}

theorem by_layers (b : derives (theory (r+1)) Q) : derives (extraTheory r) Q := by
  change Derives (calculus base woAll) (extraTheory r) (wo Q)
  apply History.countable_complete
  intro U _ _ W D e a t
  obtain ⟨h,l⟩ := (extra_iff e).mp t
  have m := (base_iff h e).mp a
  letI : Countable (model h).N := inferInstanceAs (Countable {x : U // W 0 x x})
  letI : Countable (model h).R := inferInstanceAs (Countable {x : U // W 1 x x})
  letI : Countable (model h).F := inferInstanceAs (Countable {x : U // W 2 x x})
  apply (lift_valid h e _).mpr
  apply (WO_iff m _).mpr
  by_contra no
  obtain ⟨N,t,p,s⟩ := l.submodel m Q no
  exact s ((wo_models r Q).mp b N t p)

theorem choose_checks {a : Set Formula} (f : a.Finite) (s : a ⊆ extraTheory r) :
    ∃ l : List (Request r), ∀ p ∈ a, Shape p ∨ ∃ i ∈ l, p=i.ax := by
  classical
  let A := {p // p ∈ a}
  have u (x : A) : ∃ i : Request r, Shape x.val ∨ x.val=i.ax := by
    rcases s x.property with v|⟨i,y⟩
    · exact ⟨.has 0,.inl v⟩
    exact ⟨i,.inr y⟩
  choose g k using u
  letI : Finite A := f
  have v := Set.finite_range g
  refine ⟨v.toFinset.toList,?_⟩
  intro p h
  rcases k ⟨p,h⟩ with m|m
  · exact .inl m
  exact .inr ⟨g ⟨p,h⟩,Finset.mem_toList.mpr (v.mem_toFinset.mpr ⟨_,rfl⟩),m⟩

theorem finite_layers (b : derives (theory (r+1)) Q) :
    ∃ l : List (Request r), ∀ M : Model, Numeric M → ∀ S : ℚ → M.F → Prop,
      (∀ a ∈ l, a.satisfied M S) → WO M Q := by
  have h : Derives (calculus base woAll) (extraTheory r) (wo Q) := by_layers b
  obtain ⟨a,f,i,t⟩ := h.support
  obtain ⟨l,u⟩ := choose_checks f i
  refine ⟨l,?_⟩
  intro M m S k
  letI := inhab M
  have j : ∀ p ∈ a, Valid (assignAux S) (fun _ => True) p := by
    intro p v
    rcases u p v with z|⟨b,e,rfl⟩
    · exact (shape_iff ⟨fun _ => False,trivial⟩).mpr (well S) _ z
    exact restore_ax S (k _ e)
  exact (WO_iff m Q).mp ((restore_low S _).mp (sound t (restore_base S m) j))

#print axioms by_layers
#print axioms finite_layers
end GapStudy.ThreeSort.Double
