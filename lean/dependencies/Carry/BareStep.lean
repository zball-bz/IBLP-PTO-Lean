import Carry.BareAxiom

/-! Index k denotes the open cut at (k+2) blocks.
Closing precisely one instance of collection yields that integer seed. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open OneY.PairPTO.Calibration Syntax
variable {n : ℕ} {p' : Formula}
def loose (n : ℕ) : Set Formula := {p | Base p ∨ p = atBlock n eachAx}
def oneMore (n : ℕ) : Set Formula := insert (atBlock n collectAx) (loose n)

theorem loose_pure (e : p' ∈ loose n) : p'.firstOrder := by
  rcases e with b|rfl
  · exact b.first
  exact at_first _ each_first

theorem more_pure (e : p' ∈ oneMore n) : p'.firstOrder := by
  rcases e with rfl|h
  · exact at_first _ collect_first
  exact loose_pure h

theorem loose_models [Nonempty U] (n : ℕ) :
    (∀ p ∈ loose n, Valid V (fun _ => True) p) ↔ ∃ M : Ground V, NoBound M.toHeadData (n+2) := by
  constructor
  · intro h
    obtain ⟨M⟩ := base_iff.mp (fun p b => h p (.inl b))
    exact ⟨M,(open_valid _ _).mp (h _ (.inr rfl))⟩
  rintro ⟨M,g⟩ p (b|rfl)
  · exact base_iff.mpr ⟨M⟩ _ b
  exact (open_valid _ _).mpr g

theorem one_more_models [Nonempty U] (n : ℕ) :
    (∀ p ∈ oneMore n, Valid V (fun _ => True) p) ↔
      (∀ p ∈ plus (n+2), Valid V (fun _ => True) p) := by
  rw [plus_models]
  constructor
  · intro h
    obtain ⟨M⟩ := base_iff.mp (fun p b => h p (.inr (.inl b)))
    exact ⟨M,(add_valid _ _).mp ⟨h _ (.inr (.inr rfl)),h _ (.inl rfl)⟩⟩
  rintro ⟨M,g⟩ p h
  obtain ⟨a,b⟩ := (add_valid _ _).mpr g
  rcases h with rfl|k|rfl
  · exact b
  · exact base_iff.mpr ⟨M⟩ _ k
  exact a

theorem transfer {A B : Set Formula}
    (pureA : ∀ p ∈ A, p.firstOrder) (pureB : ∀ p ∈ B, p.firstOrder)
    (models : ∀ {U : Type} [Nonempty U] {V : ℕ → U → U → Prop},
        (∀ p ∈ B, Valid V (fun _ => True) p) → (∀ p ∈ A, Valid V (fun _ => True) p))
    {φ : Formula} (l : Derives (Readback.thin ∅) A φ) : Derives (Readback.thin ∅) B φ := by
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D non b h
  apply sound l b
  intro p e
  apply (Defined.pure_valid non (pureA p e)).mpr
  exact models (fun q y => (Defined.pure_valid non (pureB q y)).mp (h q y)) p e

theorem one_more (n : ℕ) (φ : Formula) :
    Derives (Readback.thin ∅) (oneMore n) φ ↔ Derives (Readback.thin ∅) (plus (n+2)) φ :=
  ⟨transfer (fun _ e => more_pure e) (fun _ e => plus_pure e)
      (fun h => (one_more_models n).mpr h),
   transfer (fun _ e => plus_pure e) (fun _ e => more_pure e)
      (fun h => (one_more_models n).mp h)⟩

theorem collect_seed (n : ℕ) :
    (OneY.PairPTO.seedWord (n+3)).val.values = [1,n+4] ∧
    pto (oneMore n)=OneY.PairPTO.seedRank (n+3) := by
  have s : types (oneMore n)=types (plus (n+2)) :=
    Set.ext fun _ => exists_congr fun Q => and_congr (one_more n (Original.wo Q)) Iff.rfl
  refine ⟨rfl,?_⟩
  calc
    pto (oneMore n) = pto (plus (n+2)) := by rw [pto,pto,s]
    _ = _ :=  (integer_points (by omega : 0<n+2)).2

#print axioms loose_models
#print axioms one_more_models
#print axioms one_more
#print axioms collect_seed
end OmegaY.PTO.Gap.Thin.Bare.Reglue
