import GapNext.CheckerLocal

/-! Genuine equality is obtained by quotienting the names. The third coherence clause gives transitivity and the fourth makes every relation well-defined on the quotient. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {B P Q : N → Prop} {e r b m n : N} {i j k l : ℕ}


noncomputable section

structure Lawful (R : Raw W) (B : N → Prop) : Prop where
  refl : ∀ x, Same R B x x
  symm : ∀ {x y}, Same R B x y → Same R B y x
  trans : ∀ {x y z}, Same R B x y → Same R B y z → Same R B x z
  valid : ∀ i {x y z t}, Same R B x y → Same R B z t → (Atom R B i x z ↔ Atom R B i y t)

theorem coherent (p : ∀ r, Coherent R B r) : Lawful R B := by
  have k (x y z t i : N) : Same R B x x ∧ (Same R B x y → Same R B y x) ∧
      (Same R B x y → Same R B y z → Same R B x z) ∧
      (Same R B x y → Same R B z t → (Atom R B i x z ↔ Atom R B i y t)) := by
    have f := p (R.pair x (R.pair y (R.pair z (R.pair t (R.pair i R.zero)))))
    simp only [Coherent,coord_step,show ∀ q, coord R q 0=R.left q from fun _ => rfl,
      R.left_pair,R.right_pair] at f
    exact f
  exact ⟨fun x => (k x x x x x).1,fun {x y} => (k x y x x x).2.1,
    fun {x y z} => (k x y z z z).2.2.1,fun i {_ _ _ _} => (k _ _ _ _ i).2.2.2⟩

namespace Lawful
variable (h : Lawful R B)
def quotient : Setoid N := ⟨Same R B,h.refl,h.symm,h.trans⟩
abbrev U := Quotient h.quotient

def name (x : N) : h.U := Quotient.mk _ x
theorem onto (x : h.U) : ∃ n, h.name n=x := Quotient.exists_rep _

def rel (i : ℕ) : h.U → h.U → Prop :=
  Quotient.lift₂ (Atom R B (Numeric.num R i)) fun _ _ _ _ s t => propext (h.valid _ s t)

theorem equality {x y : N} : h.name x=h.name y ↔ Same R B x y :=
  ⟨Quotient.exact,@Quotient.sound N h.quotient x y⟩

theorem atomic (i : ℕ) (x y : N) :
    h.rel i (h.name x) (h.name y) ↔ Atom R B (Numeric.num R i) x y := Iff.rfl

theorem mapped (σ : ℕ → N) (i : ℕ) (x : N) :
    h.name ∘ update σ i x=update (h.name ∘ σ) i (h.name x) := by
  funext j
  by_cases d : j=i
  · subst j; simp
  simp [d]

end Lawful

#print axioms coherent
end
end GapStudy.GapNext.Ceiling.Checker
