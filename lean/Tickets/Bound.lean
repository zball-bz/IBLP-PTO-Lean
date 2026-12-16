import Tickets.Defining

/-! End of the argument about definitions and storage. The hypotheses
in this module only mention individual finite positions and their
geometric transformations, not models of arithmetic or provability. -/
namespace GapStudy.Refutation
open Scale ThreeSort ThreeSort.Arithmetic ThreeSort.Arithmetic.Primitive
variable {C : Scale} {S : Supplies C} {H : Clock C}

namespace Storage
variable (B : Storage S H)

def Series :=
  ∀ s, ∃ d, ∀ ⦃w⦄ (X : S.R.D w), d ≤ C.pay w → ∀ m : ℕ,
    ∃ v : ℕ → C.G.W, ∃ f : ∀ i, C.G.Hom w (v i), (∀ i, i ≤ m → s ≤ C.pay (v i)) ∧
      ∀ i, i<m → ∀ ⦃u⦄ (g : C.G.Hom (v i) u), ∃ z, ∃ k : C.G.Hom (v (i+1)) z,
        s ≤ C.pay z ∧ B.Carries (.member (i+1) (S.R.map g (S.R.map (f i) X)))
          (.member (i+1) (S.R.map k (S.R.map (f (i+1)) X)))

structure External (q : Presented) where
  E (w) : S.R.D w
  map ⦃w v⦄ (f : C.G.Hom w v) : S.R.map f (E w) = E v
  answer (w n) : B.basic (.member n (E w)) ↔ Answer.old q (H.height w) n
  clean ⦃u w⦄ (p : S.Request u) (n : ℕ) : ¬ B.saved p (.member n (E w))

variable {B} {m : ℕ} (h : B.Moves m)

theorem batch (p : B.Series) : (B.ledger h).Batch := by
  intro s
  obtain ⟨d,t⟩ := p s
  refine ⟨d,?_⟩
  intro w X e l
  obtain ⟨v,f,r,k⟩ := t X e l
  refine ⟨v,f,r,?_⟩
  intro i a u g b
  obtain ⟨z,j,c,v⟩ := k i a g
  exact ⟨z,j,c,carries _ _ v b⟩

def external {q : Presented} (e : B.External q) : Special (B.ledger h) H q where
  E := e.E
  pass := fun f => e.map f
  correct w n := by
    change B.pos w (.member n (e.E w)) ↔ _
    rw [pos_iff,← e.answer]
    refine or_iff_left ?_
    rintro ⟨u,p,f,_⟩
    exact e.clean p n f

def realize {q : Presented} {β : Ordinal.{0}} (l : H.below β) (p : B.Series)
    (e : B.External q) (d : Allocate B.rights m) : Realization m β q :=
  ⟨C,B.ledger h,B.system h,H,l,batch h p,external h e,h.works d,declarations h d⟩

include h in
theorem bound {q : Presented} {β : Ordinal.{0}} (l : H.below β) (p : B.Series)
    (e : B.External q) (d : Allocate B.rights m) (t : derives (Tagged.T (m+1)) q.declared) :
    q.otp < β := strict (realize h l p e d) t

#print axioms bound
end Storage
end GapStudy.Refutation
