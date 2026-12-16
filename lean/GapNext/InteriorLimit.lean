import GapNext.InteriorPersist

/-! No finite set of valid closed strict Σ₂ statements can recover the open WO spectrum over the base. The conclusion survives the addition of the omega-offset horizon and finitely many individual WO results. -/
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

theorem limits {L : List Formula} (e : ∀ p∈L, Limited d₀ p) :
    pto (theory L)<pto (loose d₀) :=
  strict (fun _ h => (e _ h).shape.first) (limited e)

theorem no_basis {L : List Formula} (e : ∀ p∈L, Limited d₀ p) :
    ¬∀ Q : Declared.Order, proves (loose d₀) Q → proves (theory L) Q := by
  intro h
  exact (limits e).not_ge (pto_le fun Q p => otp_le (h Q p))

theorem together_wo (S : Flight.Stage d₀) {L : List Formula} (e : ∀ p∈L, Limited d₀ p) :
    pto (S.language ∪ {p | p∈L})<pto (loose d₀) := by
  have q : Local d₀ (S.rows++L) := fun T h => together (S.small T h) (limited e T h)
  have w : S.language ∪ {p | p∈L}=theory (S.rows++L) := by
    ext p
    simp only [Flight.Stage.language,theory,Set.mem_union,Set.mem_ofPred_eq,List.mem_append]
    tauto
  rw [w]
  exact strict (fun p h => (List.mem_append.mp h).elim (S.typed _) (fun h => (e p h).shape.first)) q

theorem nonfinite (n : ℕ) (L : List Formula)
    (closed : ∀ p∈L, ∀ i, ¬p.free false i)
    (simple : ∀ p∈L, Outer p) :
    ¬∀ {X : Type} [Nonempty X] {T : ℕ → X → X → Prop},
      (∀ p∈theory L, Valid T (fun _ => True) p) ↔
      ∀ p∈segment n, Valid T (fun _ => True) p := by
  intro z
  have e : ∀ p∈L, Limited n p := fun p h =>
    ⟨closed p h,simple p h,fun u => z.mpr u _ (.inr h)⟩
  apply no_basis e
  intro Q p
  have pure : ∀ p∈theory L, Formula.firstOrder p := fun p t =>
    t.elim (fun h => h.first) (fun h => (simple _ h).first)
  exact (proof_iff pure _).mpr fun W l =>
    (proof_iff (fun _ h => segment_pure h) _).mp ((exact_segment _ _).mpr p) W (z.mp l)

#print axioms together_wo
#print axioms nonfinite
end Fragment
end GapStudy.GapNext.Offset
