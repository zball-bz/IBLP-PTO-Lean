/-
Countable completeness proof adapted from OneYTruth/Gap/Readback.lean
in Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be,
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here use the
tagged three-sorted base and preserve the true numeric theory.
-/
import IBLPHistory.Lower

namespace GapStudy.History
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open ThreeSort ThreeSort.Arithmetic OmegaY.PTO.Gap
variable {r : ℕ} {X : IBLP.Diagram}

theorem countable_complete {Γ : Set Formula} {p : Formula}
    (h : ∀ {N : Type} [Nonempty N] [Countable N] (W : ℕ → N → N → Prop)
      (D : (N → Prop) → Prop), (∃ A, D A) → (∀ p ∈ base, Valid W D p) →
        (∀ q ∈ Γ, Valid W D q) → Valid W D p) :
    Derives (calculus base woAll) Γ p := by
  let T : Second.Theory := ⟨base,woAll,Γ⟩
  by_contra no
  have consistent : ¬T.proves p.neg.neg := by
    intro d
    exact no (Second.Theory.prop1 d fun _ k => by simpa using k)
  let t : T.Cond := ⟨p.neg,consistent⟩
  obtain ⟨G,m,dir,full⟩ := meet_dense t Second.Theory.Cond.settles Second.Theory.Cond.dense
  let M : T.Diagram := ⟨G,⟨_,m⟩,dir,full⟩
  letI : Nonempty M.Dom := ⟨M.num 0⟩
  letI : Countable M.Dom := Function.Surjective.countable M.onto
  have valid := h M.symb M.domain ⟨_,M.admits 0⟩
    (fun q b => M.valid_of_proves q (.base b)) (fun q u => M.valid_of_proves q (.hyp u))
  have pos := (M.truth _).mpr (valid M.num M.set M.admits)
  exact (M.has_neg _).mp ⟨t,m,le_refl t⟩ pos

def CountableSemantic (r : ℕ) (X : IBLP.Diagram) :=
  ∀ (M : ThreeSort.Model) [Countable M.N] [Countable M.R] [Countable M.F],
    Numeric M → LevelCA M r → TrueArithmetic M →
    ∀ A : SetTree.Arithmetic M.pred (Arithmetic.Reals M), Terminates M A.raw X

theorem of_countable (h : CountableSemantic r X) : Semantic r X := by
  have d : Derives (calculus base woAll) (Tagged.T r ∪ liftFormula '' numberTruth)
      (liftFormula (terminateAx X)) := by
    apply countable_complete
    intro N _ _ W D ne b e
    obtain ⟨i,a⟩ := (Tagged.T_models (d:=r) ne).mp (fun _ z => e _ (.inl z))
    letI : Countable (Tagged.model i).N := inferInstanceAs (Countable {x : N // W 0 x x})
    letI : Countable (Tagged.model i).R := inferInstanceAs (Countable {x : N // W 1 x x})
    letI : Countable (Tagged.model i).F := inferInstanceAs (Countable {x : N // W 2 x x})
    have m := (base_iff i ne).mp b
    have t : TrueArithmetic (Tagged.model i) := fun q v =>
      (lift_valid i ne q).mp (e _ (.inr ⟨q,v,rfl⟩))
    obtain ⟨A⟩ := Inner.lift_old m a
    exact (lift_valid i ne _).mpr (of_no_run A X (h _ m a t A))
  intro M m a t A
  apply no_run_of_valid A X
  apply (lift_back M _).mp
  apply sound d (base_back m)
  rintro _ (z|⟨p,l,rfl⟩)
  · exact T_back a _ z
  exact (lift_back M _).mpr (t p l)

theorem countable_iff : CountableSemantic r X ↔ Semantic r X :=
  ⟨of_countable,fun e M _ _ _ => e M⟩

theorem reads_of_countable (p : ∀ n, CountableSemantic r (IBLP.op X n)) : Reads r X :=
  fun n => of_countable (p n)

#print axioms of_countable
#print axioms reads_of_countable
end GapStudy.History
