import ZThree.DoubleIso

/-! The double-definition theory in the same finitary calculus.
The displayed parameter d is the leading existential block bound
on the two sides, so the intended comparison is with T(d-1). -/
namespace GapStudy.ThreeSort.Double
open Function Tagged OneY.PairPTO.ACA.Second Formula
variable {U : Type} {W : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
    {σ : ℕ → U} {ζ : ℕ → U → Prop} {h : Sorted W}
    {s : Slots} {ρ : Env (model h)} {j n d r : ℕ} {g t : Option ℕ}
    {k : Kind} {p q : Front}
open OneY.PairPTO.Calibration Arithmetic OmegaY.PTO.Gap

def pairAx (k : Kind) (p q : Front) : Formula :=
  let d := max (depth p.full) (depth q.full)
  let s := freeSlots (d+1)
  .imp (guards s (max (span p) (span q)))
    (.imp (checkPair none k p q d s) (write none none k p d s))

def theory (d : ℕ) : Set Formula :=
  {a | Shape a ∨ ∃ k p q, co d p ∧ co d q ∧ a=pairAx k p q}

theorem pair_real (h : Sorted W) (ne : ∃ A, D A) (k : Kind) (p q : Front) :
    Valid W D (pairAx k p q) ↔ ∀ ρ : Env (model h),
      decides (whole _) ρ k p q → finds (whole _) (whole _) ρ k p := by
  let d := max (depth p.full) (depth q.full)
  have t := Nat.le_max_left (depth p.full) (depth q.full)
  have l := Nat.le_max_right (depth p.full) (depth q.full)
  unfold pairAx
  refine guarded (P:=fun ρ : Env (model h) =>
    decides (whole _) ρ k p q → finds (whole _) (whole _) ρ k p) ne ?_
  intro σ ζ ρ u
  rw [real_imp]
  exact imp_congr (checkPair_real none _ _ _ t l (free_fresh (d+1)) u)
    (write_real none none _ _ t (free_fresh (d+1)) (u.weaken (Nat.le_max_left ..)))

theorem theory_models [Nonempty U] (ne : ∃ A, D A) :
    (∀ a ∈ theory (r+1), Valid W D a) ↔ ∃ h : Sorted W, DeltaCA (model h) r := by
  constructor
  · intro b
    have z := (shape_iff ne).mp (fun a l => b a (.inl l))
    exact ⟨z,fun k p q u v => (pair_real z ne _ _ _).mp (b _ (.inr ⟨k,p,q,u,v,rfl⟩))⟩
  rintro ⟨u,b⟩ a (e|⟨k,p,q,s,t,rfl⟩)
  · exact (shape_iff ne).mpr u _ e
  exact (pair_real u ne _ _ _).mpr (b _ _ _ s t)

theorem back {M : Model} (d : DeltaCA M r) :
    ∀ p ∈ theory (r+1), Valid (assign M) (fun _ => True) p := by
  letI := inhab M
  exact (theory_models ⟨fun _ => False,trivial⟩).mpr ⟨sorted M,(iso_delta (iso M) r).mpr d⟩

theorem wo_models (r : ℕ) (q : Declared.Order) :
    derives (theory (r+1)) q ↔ ∀ M : Model, Numeric M → DeltaCA M r → WO M q := by
  constructor
  · intro e M k d
    exact (WO_iff k q).mp ((lift_back M _).mp (sound
      (show Derives (calculus base woAll) (theory (r+1)) (wo q) from e) (base_back k) (back d)))
  intro u
  change Derives (calculus base woAll) (theory (r+1)) (wo q)
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D e a b
  obtain ⟨v,l⟩ := (theory_models e).mp b
  have m := (base_iff v e).mp a
  exact (lift_valid v e _).mpr ((WO_iff m q).mpr (u _ m l))

theorem extends_level (r : ℕ) {q : Declared.Order}
    (h : derives (T r) q) : derives (theory (r+1)) q :=
  (wo_models r q).mpr fun M m d => (level_WO r q).mp h M m d.level

#print axioms theory_models
#print axioms wo_models
#print axioms extends_level
end GapStudy.ThreeSort.Double
