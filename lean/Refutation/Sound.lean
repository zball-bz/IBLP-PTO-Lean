import Refutation.Invariant

/-! Soundness for the actual upstream Hilbert rules, including eigenvariables. -/
namespace GapStudy.Refutation.Language
open OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration Formula Function
variable {S : Site} {A : Fibre S} (L : Language A) {p : Formula}

def Valid (p : Formula) : Prop := ∀ ⦃w⦄ (ρ : ℕ → A.D w), L.force ρ p

theorem logical (a : Logical p) : L.Valid p := by
  intro w ρ
  cases a with
  | taut h => exact L.tautology _ h
  | refl x => exact (L.equiv _).refl _
  | replace r =>
    rw [L.imp]
    intro v f e
    rw [L.imp]
    intro u g b
    exact (L.rename r (L.incE g e)).mp b
  | introNum r =>
    rw [L.imp]
    exact fun _ _ h => L.add ((L.num r).mpr h)
  | introSet r =>
    rw [L.imp]
    exact fun _ _ h => (L.set r).mpr h
  | @spec x y p q r =>
    rw [L.imp]
    exact fun _ _ h => (L.num r).mp (L.inst _ _ h)
  | specSet r =>
    rw [L.imp]
    intro v f h
    rw [L.allSet] at h
    exact (L.set r).mp h

theorem rule {n : ℕ} {s : Fin n → Formula} (a : Rule n s p)
    (m : ∀ i, L.Valid (s i)) : L.Valid p := by
  cases a with
  | logical a => exact L.logical a
  | mp e =>
    intro w ρ
    have h := m 1 ρ
    rw [e] at h
    exact L.mp h (m _ _)
  | gen =>
    intro w ρ
    rw [L.all]
    exact fun _ _ _ => m _ _
  | genSet =>
    intro w ρ
    rw [L.allSet]
    exact m _ _
  | @elim s p q i e t =>
    intro w ρ
    rw [L.imp]
    intro v f h
    apply L.reg
    intro u g
    obtain ⟨z,k,x,b⟩ := h g
    have c := m 0 (update (A.push (S.comp g k) (A.push f ρ)) i x)
    rw [e] at c
    exact ⟨z,k,(L.fresh i x t).mp (L.mp c b)⟩
  | elimSet e _ =>
    intro w ρ
    rw [L.imp]
    intro v f h
    have c := m 0 (A.push f ρ)
    rw [e] at c
    exact L.mp c h

theorem sound {B Γ : Set Formula} {wo : Nat.Partrec.Code → Formula}
    (b : ∀ q ∈ B, L.Valid q) (h : ∀ q ∈ Γ, L.Valid q)
    (d : Derives (calculus B wo) Γ p) : L.Valid p := by
  induction d with
  | base a => exact b _ a
  | hyp a => exact h _ a
  | rule a _ ih => exact L.rule a ih

#print axioms sound
end GapStudy.Refutation.Language
