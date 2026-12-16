import ZThree.DoubleTheory

/-! Equivalence with the usual Σ/Π presentation of double
definitions, both free-parameter sorts and both output types
retained. -/
namespace GapStudy.ThreeSort.Double
variable {M : Model} {r : ℕ}

def PairedCA (M : Model) (d : ℕ) :=
  ∀ (k : Kind) (p q : Front), blocks false p.signs ≤ d → blocks true q.signs ≤ d →
    ∀ ρ : Env M, (∀ x, p.eval (ρ.bind k x) ↔ q.eval (ρ.bind k x)) →
      ∃ y : M.Out k, ∀ x, M.belongs k x y ↔ p.eval (ρ.bind k x)

theorem negate_co (p : Front) : blocks false p.negate.signs=blocks true p.signs := by
  have h := flip_not true p.signs
  rw [Bool.not_true] at h
  simp [blocks,Front.negate_signs,h]

theorem standard_iff : DeltaCA M r ↔ PairedCA M (r+1) := by
  constructor
  · intro d k p q f g ρ e
    have h : co (r+1) q.negate := (negate_co q).trans_le g
    have a := d k p q.negate f h ρ (fun x => by
      simpa only [read_whole,Front.negate_eval,not_not] using e x)
    obtain ⟨y,_,l⟩ := a
    exact ⟨y,fun x => (l x).trans (read_whole p _)⟩
  intro d k p q f g ρ e
  have h : q.negate.level≤r+1 := (q.negate_level).trans_le g
  obtain ⟨y,l⟩ := d k p q.negate f h ρ (fun x => by
    rw [Front.negate_eval];simpa only [read_whole] using e x)
  refine ⟨y,?_,fun x => (l x).trans (read_whole p _).symm⟩
  cases k <;> trivial

theorem conventional_models {U : Type} [Nonempty U]
    {W : ℕ → U → U → Prop} {D : (U → Prop) → Prop} (ne : ∃ A, D A) :
    (∀ p ∈ theory (r+1), OneY.PairPTO.ACA.Second.Valid W D p) ↔
      ∃ h : Tagged.Sorted W, PairedCA (Tagged.model h) (r+1) :=
  (theory_models ne).trans (exists_congr fun _ => standard_iff)

#print axioms standard_iff
#print axioms conventional_models
end GapStudy.ThreeSort.Double
