import GapNext.CheckerCompile

/-! A single semidecision procedure covers every program proved well-ordered in the weak theory. Positive instances in other arithmetical models have no successful bounded diagram. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {B P Q : N → Prop} {e r b m n : N} {i j k l : ℕ}


noncomputable section
def test := Build.evaluator task.schema
def index := test.code

theorem certified (Q : Declared.Order) (p : ThreeSort.Arithmetic.derives Weak.W Q) :
    standard index (Numeric.request Q) (Numeric.request Q) := by
  rw [index,test,Gate.code_spec]
  apply Gate.compact
  rintro ⟨A,u⟩
  obtain ⟨U,V,f,M⟩ := model fun r => (Build.correct _).mp (u r)
  exact Test.excludes Q p M

def Responses (C : Schema) (R : Raw W) (e m : N) (B : N → Prop) :=
  ∀ r, W lessIndex (numer R R.zero) m → W lessIndex (numer R r) m →
    W lessIndex (numer R (R.S r)) m → W lessIndex (numer R e) m →
    (∀ p∈C.nodes, W lessIndex (C.fresh R p (values R r)) m) → C.Local R e r B

def Prefix (R : Raw W) (m : N) (B : N → Prop) :=
  ∃ b, ∀ i, W lessIndex i m → (bits R b i ↔ B i)

theorem sound (a : Transfer standard W P) (R : Raw W) (e : N) (h : W index e e)
    (w : ∀ m, ∃ B, Responses task.schema R e m B ∧ Prefix R m B) : False := by
  obtain ⟨n,m,q,p⟩ := test.unsatisfied a R e h
  obtain ⟨B,t,b,u⟩ := w m
  obtain ⟨r,l,v⟩ := p b
  have g := (q r l)
  obtain ⟨k,l,y,z⟩ := Build.base_fits _ g
  exact v ((Gate.agree g u).mpr ((Build.correct _).mpr (t r k l y z (Build.fits _ g))))

#print axioms certified
#print axioms sound
end
end GapStudy.GapNext.Ceiling.Checker
