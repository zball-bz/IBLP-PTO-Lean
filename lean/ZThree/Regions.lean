import ZThree.Panels

/-! Simultaneous forcing and ordinary evaluation with an additional
variable ordinal bound. A quantifier over an earlier endpoint is
implemented by a canonical-order guard on the common stage.
-/
namespace GapStudy.ThreeSort.Local.Obj.Query
open Function Space
variable {M : Model} {D : Basis M} {A : Space D}
    {P a b t : Obj D} {L F : Symbols D}

def Below (P a b : Obj D) (L : Symbols D) (σ : ℕ → Obj D) (p : Obj D) : Query → Prop
  | .eq i j => σ i=σ j
  | .mem i j => Obj.mem (σ i) (σ j)
  | .order i j => before (σ i) (σ j)
  | .relation n i j => L n (σ i) (σ j) p
  | .neg q => Deny P (fun r => Below P a b L σ r q) p
  | .and q r => Below P a b L σ p q ∧ Below P a b L σ p r
  | .ex i q => Positive P (fun r => ∃ y, Obj.mem y a ∧ before y b ∧
      Below P a b L (update σ i y) r q) p

def Restricted (a b : Obj D) (L : Symbols D) (σ : ℕ → Obj D) (p : Obj D) : Query → Prop
  | .eq i j => σ i=σ j
  | .mem i j => Obj.mem (σ i) (σ j)
  | .order i j => before (σ i) (σ j)
  | .relation n i j => L n (σ i) (σ j) p
  | .neg q => ¬ Restricted a b L σ p q
  | .and q r => Restricted a b L σ p q ∧ Restricted a b L σ p r
  | .ex i q => ∃ y, Obj.mem y a ∧ before y b ∧ Restricted a b L (update σ i y) p q

theorem restrict_force (e : ∀ y, Obj.mem y t ↔ Obj.mem y a ∧ before y b)
    (l : ∀ n x y p, Obj.mem x a → Obj.mem y a → (L n x y p ↔ F n x y p))
    (σ : ℕ → Obj D) (k : ∀ i, Obj.mem (σ i) a) (p : Obj D) (φ : Query) :
    Below P a b L σ p φ ↔ Force P t F σ p φ := by
  induction φ generalizing σ p with
  | eq | mem | order => rfl
  | relation => exact l _ _ _ _ (k _) (k _)
  | neg q ih =>
    rw [Below,Force]
    exact Iff.of_eq (congrArg (fun f => Deny P f p)
      (funext fun x => propext (ih σ k x)))
  | and _ _ ih jh => exact and_congr (ih σ k _) (jh σ k _)
  | ex i q ih =>
    rw [Below,Force]
    refine Iff.of_eq (congrArg (fun f => Positive P f p) (funext fun x => propext ?_))
    refine exists_congr fun y => ?_
    rw [e,and_assoc]
    refine and_congr_right fun d => and_congr_right fun _ => ih _ ?_ _
    intro j
    by_cases h : j=i
    · simpa [h] using d
    rw [update_of_ne h];exact k _

end GapStudy.ThreeSort.Local.Obj.Query

namespace GapStudy.ThreeSort.Local.Obj.Panel
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A S : Space D} {P G g z : Obj D} {φ : Query}
    {X : Type} {τ : Input D X} {u v : X → Obj D}
    {σ : X → ℕ → Obj D}
    (H : Panel W K A P G φ g z)
include H

theorem assertion_below (a : Mark W τ u) (b : Mark W τ v) (k : Track W (level A) τ)
    (m : Marked W τ σ) (ψ : Query) :
    Assertion W (level A) (omegaObj D) P τ
      (fun x p => ψ.Below P (level A) (u x) (BoundedSymbols W K A G g (u x) (v x)) (σ x) p)
      (fun t x p => ψ.Restricted t (u x) (BoundedSymbols W K A G g (u x) (v x)) (σ x) p) := by
  induction ψ generalizing X with
  | eq i j => exact Assertion.constant H.setup (Plain.eq (m i) (m j)) P
  | mem i j => exact Assertion.constant H.setup (Plain.mem (m i) (m j)) P
  | order i j => exact Assertion.constant H.setup (Plain.before (m i) (m j)) P
  | relation n i j =>
    exact Assertion.atom H.setup H.force.has H.positions k
      (H.signal n a.fst b.fst (m i).fst (m j).fst (Mark.snd _ _))
      (fun _ _ => H.regular _ _ n _ _)
  | neg _ ih => exact (ih a b k m).neg H.force.has
  | and _ _ ih jh => exact (ih a b k m).and H.setup (jh a b k m)
  | ex i _ ih =>
    have d := Assertion.constant H.setup (Plain.before (Mark.snd W τ) a.fst) P
    have t := ih a.fst b.fst (k.up H.setup) (m.bind i)
    exact (d.and H.setup t).ex H.setup H.force.has H.positions k

#print axioms assertion_below
end GapStudy.ThreeSort.Local.Obj.Panel
