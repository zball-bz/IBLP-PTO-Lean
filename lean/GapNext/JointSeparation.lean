import GapNext.JointConstants

/-! Only finitely many actual parameters of a bounded formula need to fit
in a single window. The ambient assignment and the ambient bad class are never collected. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
open Bare Bare.Reglue
variable {K : Ground V}
namespace Diagram
variable (F : Diagram K) {b c d : Limit K.toHeadData}
noncomputable section

theorem fit (σ : ℕ → F.Obj) (n : ℕ) :
    ∃ b, ∀ i, i < n → ∃ x, F.put b x=σ i := by
  induction n with
  | zero => exact ⟨start K,fun i e => False.elim ((Nat.not_lt_zero _) e)⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih
    obtain ⟨c,x,r⟩ := F.represented (σ n)
    refine ⟨max b c,?_⟩
    intro i e
    rcases (Nat.lt_succ_iff.mp e).lt_or_eq with l|rfl
    · obtain ⟨y,p⟩ := h _ l
      exact ⟨_,(F.move (le_max_left ..) y).trans p⟩
    exact ⟨_,(F.move (le_max_right ..) x).trans r⟩

theorem subset {p : Formula} (m : Matrix true p) (f : ¬p.free false 2)
    (σ : ℕ → F.Obj) (ζ : ℕ → F.Obj → Prop) :
    ∃ a, ∀ x, Mem F.rel x a ↔ Mem F.rel x (σ 1) ∧
      p.Real F.rel (fun _ => True) (update σ 0 x) ζ := by
  let n := max 2 p.bound
  obtain ⟨b,h⟩ := F.fit σ n
  let τ : ℕ → (F b).S.Obj := fun i =>
    if a : i < n then (h i a).choose else (F b).M.head.omega
  have t (i) (a : i < n) : F.put b (τ i)=σ i := by
    rw [show τ i=(h i a).choose from dif_pos a]
    exact (h i a).choose_spec
  have u (y : (F b).S.Obj) :
      p.Real (F b).P (fun _ => True) (update τ 0 y) (fun _ _ => False) ↔
      p.Real F.rel (fun _ => True) (update σ 0 (F.put b y)) ζ := by
    refine (m.absolute (F.emb b) (F.faithful b) (F.preimage b)
      (ρ:=F.put b ∘ update τ 0 y) (E:=fun _ => True) (θ:=ζ) (fun _ => rfl)).trans ?_
    refine (Ren.identity p).transfer ?_ (fun _ _ => rfl)
    intro j e
    by_cases r : j=0
    · subst j; simp
    simp only [id_eq,comp_apply,update_of_ne r]
    exact t j ((free_lt e).trans_le (le_max_right ..))
  obtain ⟨a,r⟩ := Canonical.separate (F b).M.head p m f τ
  refine ⟨F.put b a,?_⟩
  intro x
  have v := t 1 (show 1 < n from lt_of_lt_of_le (by decide : 1 < 2) (le_max_left ..))
  rw [←v]
  constructor
  · intro m
    obtain ⟨y,l,rfl⟩ := (F.members b _ _).mp m
    exact ((r _).mp l).imp (F.mem _ _ _).mp (u _).mp
  rintro ⟨l,w⟩
  obtain ⟨y,k,rfl⟩ := (F.members b _ _).mp l
  exact (F.mem _ _ _).mp ((r _).mpr ⟨k,(u _).mpr w⟩)

#print axioms subset
end
end Diagram
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

