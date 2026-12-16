import GapNext.InteriorPrefix

/-! For a formula with a finite existential block followed by universal quantifiers over a bounded matrix, a single outer assignment needs only finitely many witnesses. -/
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

variable {p : Formula}

theorem Outer.persist (S : Chain V d₀) (e : Outer p)
    {τ : ℕ → U} {η : ℕ → U → Prop} (h : p.Real V (fun _ => True) τ η) :
    ∃ l : List U, ∀ C : Region V d₀, C.toChain=S → (∀ x∈l, Mem V x C.carrier) →
      ∀ σ ζ, (∀ i, p.free false i → τ i=(σ i).val) →
      p.Real C.rel (fun _ => True) σ ζ := by
  induction e generalizing τ with
  | inner e => exact ⟨[],fun C _ _ _ _ d => e.reduce C h d⟩
  | both _ _ f g =>
    obtain ⟨l,q⟩ := f h.1
    obtain ⟨m,r⟩ := g h.2
    refine ⟨l++m,?_⟩
    intro C e a σ ζ d
    exact ⟨q C e (fun _ v => a _ (List.mem_append.mpr (.inl v))) _ _
        (fun _ h => d _ (.inl h)),
      r C e (fun _ v => a _ (List.mem_append.mpr (.inr v))) _ _
        (fun _ h => d _ (.inr h))⟩
  | witness i e f =>
    obtain ⟨x,w⟩ := h
    obtain ⟨l,q⟩ := f w
    refine ⟨x::l,?_⟩
    intro C t a σ ζ d
    let v : C.Obj := ⟨x,a _ List.mem_cons_self⟩
    exact ⟨v,q C t (fun _ y => a _ (List.mem_cons_of_mem _ y)) _ _
      (fun j u => by
        by_cases b : j=i
        · subst j;simp only [update_self,v]
        rw [update_of_ne b,update_of_ne b]
        exact d j ⟨by simp [b],u⟩)⟩

def ValidIn (d : ℕ) (p : Formula) :=
  ∀ {X : Type} [Nonempty X] {T : ℕ → X → X → Prop}, (∀ q∈segment d, Valid T (fun _ => True) q) →
    Valid T (fun _ => True) p

structure Limited (d : ℕ) (p : Formula) : Prop where
  closed : ∀ i, ¬p.free false i
  shape : Outer p
  valid : ValidIn d p

theorem Limited.one (e : Limited d₀ p) : Local d₀ [p] := by
  intro X T S u
  letI : Nonempty X := ⟨S.M.omega⟩
  have q := e.valid (ambient S u) (fun _ => S.M.omega) (fun _ _ => False) (fun _ => trivial)
  obtain ⟨l,d⟩ := e.shape.persist S q
  refine ⟨l,?_⟩
  intro C t a w h σ ζ _
  obtain rfl := List.mem_singleton.mp h
  exact d _ t a σ ζ fun _ h => (e.closed _ h).elim

theorem limited {L : List Formula} (e : ∀ p∈L, Limited d₀ p) : Local d₀ L := by
  induction L with
  | nil => exact fun _ _ => ⟨[],fun _ _ _ _ h => (List.not_mem_nil h).elim⟩
  | cons p l ih =>
    exact fun S u => together ((e p List.mem_cons_self).one S u)
      (ih (fun _ m => e _ (List.mem_cons_of_mem _ m)) S u)

#print axioms limited
end Fragment
end GapStudy.GapNext.Offset
