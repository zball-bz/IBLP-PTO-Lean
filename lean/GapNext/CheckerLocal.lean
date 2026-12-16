import GapNext.CheckerNames

/-! Local truth clauses. The witness direction of an existential has a designated name. The converse is checked against every proposed name. Each clause is tested on one numerical row. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {B P Q : N → Prop} {e r b m n : N} {i j k l : ℕ}


noncomputable section

def Same (R : Raw W) (B : N → Prop) (x y : N) := B (eqLoc R x y)
def Atom (R : Raw W) (B : N → Prop) (i x y : N) := B (relLoc R i x y)

def Coherent (R : Raw W) (B : N → Prop) (r : N) :=
  let v := coord R r
  Same R B (v 0) (v 0) ∧
  (Same R B (v 0) (v 1) → Same R B (v 1) (v 0)) ∧
  (Same R B (v 0) (v 1) → Same R B (v 1) (v 2) → Same R B (v 0) (v 2)) ∧
  (Same R B (v 0) (v 1) → Same R B (v 2) (v 3) →
    (Atom R B (v 4) (v 0) (v 2) ↔ Atom R B (v 4) (v 1) (v 3)))

namespace Schema
variable (C : Schema)

def Clause (R : Raw W) (B : N → Prop) (σ : ℕ → N) (y : N) : Formula → Prop
  | .eq i j => C.Holds R B (.eq i j) σ ↔ Same R B (σ i) (σ j)
  | .rel k i j => C.Holds R B (.rel k i j) σ ↔ Atom R B (Numeric.num R k) (σ i) (σ j)
  | .neg p => C.Holds R B p.neg σ ↔ ¬C.Holds R B p σ
  | .and p q => C.Holds R B (.and p q) σ ↔ C.Holds R B p σ ∧ C.Holds R B q σ
  | .ex i p =>
    (C.Holds R B (.ex i p) σ → C.Holds R B p (update σ i (C.fresh R (.ex i p) σ))) ∧
    (C.Holds R B p (update σ i y) → C.Holds R B (.ex i p) σ)
  | _ => False

structure Local (R : Raw W) (e r : N) (B : N → Prop) : Prop where
  consistent : Coherent R B r
  localRule : ∀ p ∈ C.nodes, C.Clause R B (values R r) (R.right r) p
  axiomAt : ∀ p ∈ C.rules, C.Holds R B p (values R r)
  init : C.Holds R B C.zero (fun _ => numer R R.zero)
  advance : C.Holds R B C.next (Test.step (numer R r) (numer R (R.S r)))
  failed : C.Holds R B C.fail (fun _ => numer R e)

theorem specialize {σ : ℕ → N} (l : ∀ r, C.Local R e r B) (y : N) (p : Formula)
    (h : p ∈ C.nodes) : C.Clause R B σ y p := by
  let r := R.pair (tuple R C.arity σ) y
  have c := (l r).localRule p h
  have t (i : ℕ) (q : i<C.arity) : values R r i=σ i := by
    unfold values r
    rw [R.left_pair,coord_tuple _ _ q]
  have s (i : ℕ) (x : N) : ∀ j<C.arity, update (values R r) i x j=update σ i x j := by
    intro j v
    by_cases b : j=i
    · subst j;rw [update_self,update_self]
    rw [update_of_ne b,update_of_ne b,t j v]
  have d : R.right r=y := R.right_pair _ _
  cases p with
  | eq i j =>
    have a := C.free_lt h (show (Formula.eq i j).free false i from ⟨rfl,.inl rfl⟩)
    have b := C.free_lt h (show (Formula.eq i j).free false j from ⟨rfl,.inr rfl⟩)
    rwa [Clause,C.holds_eq R t,t i a,t j b] at c
  | rel k i j =>
    have a := C.free_lt h (show (Formula.rel k i j).free false i from ⟨rfl,.inl rfl⟩)
    have b := C.free_lt h (show (Formula.rel k i j).free false j from ⟨rfl,.inr rfl⟩)
    rwa [Clause,C.holds_eq R t,t i a,t j b] at c
  | neg p => simpa only [Clause,C.holds_eq R t] using c
  | and p q => simpa only [Clause,C.holds_eq R t] using c
  | ex i p => simpa only [Clause,C.holds_eq R t,C.fresh_eq R t,d,C.holds_eq R (s i _)] using c
  | mem | exSet => exact (C.closed _ h).1.elim

#print axioms specialize
end Schema
end
end GapStudy.GapNext.Ceiling.Checker
