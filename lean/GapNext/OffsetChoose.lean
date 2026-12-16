import GapNext.OffsetBase

/-! Each exhausted model has limit offsets above any finite list of parameters. The required background conditions can be arranged uniformly before choosing the extra axioms. -/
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

theorem envelope (H : HeadData V) (L : List U) :
    ∃ t, ∀ a, Head.Trans V a → Mem V t a → ∀ x∈L, Mem V x a := by
  induction L with
  | nil => exact ⟨H.omega,fun _ _ _ _ h => (List.not_mem_nil h).elim⟩
  | cons b L ih =>
    obtain ⟨u,f⟩ := ih
    obtain ⟨t,g⟩ := (HeadBackground.base H).double b u
    refine ⟨t,?_⟩
    intro a tr w x l
    rcases List.mem_cons.mp l with rfl|l
    · exact tr _ w _ ((g _).mpr (.inl rfl))
    exact f _ tr (tr _ w _ ((g _).mpr (.inr rfl))) _ l

theorem choose (S : Chain V d₀) (v : Exhaust S.head S.R) (L : List U) :
    ∃ C : Region V d₀, C.toChain=S ∧ ∀ x∈L, Mem V x C.carrier := by
  obtain ⟨t,e⟩ := envelope S.head L
  obtain ⟨C,s,h⟩ := capture S v t
  exact ⟨C,s,e _ C.trans h⟩

def Relevant (S : Chain V d₀) (L : List Formula) :=
  ∃ l : List U, ∀ C : Region V d₀, C.toChain=S → (∀ x∈l, Mem V x C.carrier) →
    Satisfies C.rel L

theorem together {L J : List Formula} (s : Relevant S L) (t : Relevant S J) :
    Relevant S (L++J) := by
  obtain ⟨a,h⟩ := s
  obtain ⟨b,g⟩ := t
  refine ⟨a++b,?_⟩
  intro C p q u e
  rcases List.mem_append.mp e with l|l
  · exact h C p (fun _ m => q _ (List.mem_append.mpr (.inl m))) _ l
  exact g C p (fun _ m => q _ (List.mem_append.mpr (.inr m))) _ l

theorem background (C : Region V d₀) (r : Tables.Collect C.rel ∨ ∃ b, Narrow.Certificate C.rel b) :
    Satisfies C.rel shared := by
  letI : Nonempty C.Obj := ⟨C.om⟩
  have b := base_iff.mpr ⟨C.ground⟩
  intro p h
  simp only [shared,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (((a|⟨u,a,rfl⟩)|a)|a)|rfl|rfl
  · exact b _ (.outerBase (.basic (root_basic a)))
  · exact b _ (.outerBase (.head (.basic (root_basic a))))
  · exact b _ (.outerBase (marked a))
  · exact b _ (others a)
  · exact fun _ _ _ => Tables.Syntax.finite_real.mpr C.algebra
  intro σ η _
  exact real_alt.mpr
    (r.imp Tables.Syntax.collect_real.mpr (Narrow.proof_real C.core.inhabited).mpr)

#print axioms background
end Fragment
end GapStudy.GapNext.Offset
