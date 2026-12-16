import GapNext.CheckerQuotient

/-! A complete assignment of local truth bits gives a real countermodel. The witness label supplies the existential direction, and every quotient point has a tested representative. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {B P Q : N → Prop} {e r b m n : N} {i j k l : ℕ}


namespace Schema
variable {C : Schema} (u : ∀ r, C.Local R e r B) (d : Lawful R B)
include u

theorem truth (p : Formula) (t : p∈C.nodes) (σ : ℕ → N) (ζ : ℕ → d.U → Prop) :
    C.Holds R B p σ ↔ p.Real d.rel (fun _ => True) (d.name ∘ σ) ζ := by
  induction p generalizing σ with
  | eq i j =>
    exact (C.specialize u (σ:=σ) R.zero _ t).trans d.equality.symm
  | rel k i j =>
    exact (C.specialize u (σ:=σ) R.zero _ t).trans (d.atomic k _ _).symm
  | neg p ih =>
    exact (C.specialize u (σ:=σ) R.zero _ t).trans (not_congr (ih (C.closed _ t).2 σ))
  | and p q ih jh =>
    have a := (C.closed _ t).2
    exact (C.specialize u (σ:=σ) R.zero _ t).trans
      (and_congr (ih a.1 σ) (jh a.2 σ))
  | ex i p ih =>
    have a : p∈C.nodes := (C.closed _ t).2
    rw [Real]
    constructor
    · intro f
      let w := C.fresh R (.ex i p) σ
      refine ⟨d.name w,?_⟩
      rw [←d.mapped]
      exact (ih a _).mp ((C.specialize u (σ:=σ) R.zero _ t).1 f)
    rintro ⟨x,r⟩
    obtain ⟨y,rfl⟩ := d.onto x
    rw [←d.mapped] at r
    exact (C.specialize u y _ t).2 ((ih a _).mpr r)
  | mem | exSet => exact (C.closed _ t).1.elim

theorem all_rules :
    Tables.Satisfies d.rel C.rules := by
  intro p h σ ζ _
  choose f e using fun i => d.onto (σ i)
  have w : d.name ∘ f=σ := funext e
  rw [←w,←truth u d p (C.rules_in p h)]
  let r := R.pair (tuple R C.arity f) R.zero
  have s (i : ℕ) (m : i<C.arity) : values R r i=f i := by
    rw [values]
    unfold r
    rw [R.left_pair,coord_tuple R _ m]
  exact (C.holds_eq R s p).mp ((u r).axiomAt _ h)

end Schema
open Test

theorem model {e : ℕ} {B : ℕ → Prop} (u : ∀ r, task.schema.Local Raw.standardModel e r B) :
    ∃ (U : Type) (V : ℕ → U → U → Prop) (f : ℕ → U), Test.Model V f e := by
  let C := task.schema
  let A : Lawful Raw.standardModel B := coherent (fun r => (u r).consistent)
  let f (i : ℕ) := A.name (numer Raw.standardModel i)
  refine ⟨A.U,A.rel,f,Schema.all_rules u A,?_,?_,?_⟩
  · exact (Schema.truth u A _ C.zero_in _ (fun _ _ => False)).mp (u 0).init
  · intro i
    have a := (Schema.truth u A _ C.step_in _ (fun _ _ => False)).mp (u i).advance
    unfold Test.step at a
    rw [A.mapped] at a
    exact a
  exact (Schema.truth u A _ C.fail_in _ (fun _ _ => False)).mp (u 0).failed

#print axioms model
end GapStudy.GapNext.Ceiling.Checker
