import ThreeSort.Tower
import OneYTruth.Gap.DomainCode

/-! A concrete choice of the arithmetic base and the WO convention.
We use exactly the symbols, the number axioms, the induction axiom and
the WO formulas for recursive domains of the upstream development. -/
namespace GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap
open GapStudy.Fragments
open Formula Function

variable {M : Model} {U : Type} {W : ℕ → U → U → Prop} {D : (U → Prop) → Prop}

def setOfReal (M : Model) (x : M.R) := fun i => M.lower i x
def Reals (M : Model) : (M.N → Prop) → Prop := Set.range (setOfReal M)

def shift (f : ℕ → ℕ) (i : ℕ) := update (Nat.succ ∘ f) i 0

def embed : Formula → (ℕ → ℕ) → (ℕ → ℕ) → Low
  | .eq i j, f, _ => .eq (f i) (f j)
  | .rel p i j, f, _ => .rel p (f i) (f j)
  | .mem i j, f, g => .mem (f i) (g j)
  | .neg p, f, g => .neg (embed p f g)
  | .and p q, f, g => .and (embed p f g) (embed q f g)
  | .ex i p, f, g => .neg (.all .num (.neg (embed p (shift f i) g)))
  | .exSet i p, f, g => .neg (.all .real (.neg (embed p f (shift g i))))

theorem shifting {X : Type} (z : ℕ → X) (f : ℕ → ℕ) (i : ℕ) (x : X) :
    cons z x ∘ shift f i = update (z ∘ f) i x := by
  funext j
  by_cases h : j=i
  · subst j
    simp [shift,cons]
  simp [shift,h,cons]

theorem real_updates (z : ℕ → M.R) (f : ℕ → ℕ) (i : ℕ) (x : M.R) :
    setOfReal M ∘ (cons z x ∘ shift f i) =
      update (setOfReal M ∘ (z ∘ f)) i (setOfReal M x) := by
  rw [shifting]
  funext j
  by_cases h : j=i
  · subst j
    simp
  simp [h]

theorem embed_eval (p : Formula) (f g : ℕ → ℕ) (ρ : Env M) :
    (embed p f g).eval ρ ↔
      p.Real M.pred (Reals M) (ρ.n ∘ f) (setOfReal M ∘ (ρ.r ∘ g)) := by
  induction p generalizing ρ f g with
  | eq | rel | mem => rfl
  | neg p ih => exact not_congr (ih _ _ _)
  | and _ _ ih jh => exact and_congr (ih _ _ _) (jh _ _ _)
  | ex i p ih =>
    rw [embed,Low.eval,Low.eval,Real]
    simp only [Low.eval,ih,Env.bind,Model.Val,shifting,not_forall,not_not]
  | exSet i p ih =>
    rw [embed,Low.eval,Low.eval,Real]
    simp only [Low.eval,ih,Env.bind,Model.Val,real_updates,not_forall,not_not]
    constructor
    · rintro ⟨x,t⟩
      exact ⟨_,⟨x,rfl⟩,t⟩
    rintro ⟨_,⟨x,rfl⟩,t⟩
    exact ⟨x,t⟩

def liftFormula (p : Formula) : Formula := Tagged.statement (.low (embed p id id))

theorem lift_valid (h : Tagged.Sorted W) (ne : ∃ A, D A) (p : Formula) :
    Valid W D (liftFormula p) ↔ Valid (Tagged.model h).pred (Reals (Tagged.model h)) p := by
  rw [liftFormula,Tagged.statement_iff h ne]
  let M := Tagged.model h
  constructor
  · intro u σ η t
    obtain ⟨r,e⟩ := Classical.axiomOfChoice (show ∀ j, ∃ x, setOfReal M x = η j from t)
    obtain ⟨c⟩ := M.fam
    let v : Env M := ⟨σ,r,fun _ => c⟩
    have g : setOfReal M ∘ (v.r ∘ id) = η := funext e
    have a := (embed_eval p id id v).mp (u v)
    rw [g] at a
    exact a
  intro u ρ
  exact (embed_eval p id id ρ).mpr (u _ _ (fun j => ⟨ρ.r j,rfl⟩))

def base : Set Formula := liftFormula '' {p | Base paBase p}

theorem base_iff (h : Tagged.Sorted W) (ne : ∃ A, D A) :
    (∀ p ∈ base, Valid W D p) ↔ ModelOf paBase (Tagged.model h).pred (Reals (Tagged.model h)) := by
  constructor
  · intro t
    obtain ⟨r⟩ := (Tagged.model h).real
    exact ⟨⟨_,r,rfl⟩,fun p e => (lift_valid h ne _).mp (t _ ⟨p,e,rfl⟩)⟩
  rintro m _ ⟨p,e,rfl⟩
  exact (lift_valid h ne _).mpr (m.base p e)

def woAll (c : Nat.Partrec.Code) := liftFormula (Descent.paperWO c)
def wo (q : Declared.Order) := liftFormula (Descent.declaredWO q.dom q.rel)

theorem wo_valid (h : Tagged.Sorted W) (ne : ∃ A, D A)
    (b : ∀ p ∈ base, Valid W D p) (q : Declared.Order) :
    let M := Tagged.model h
    Valid W D (wo q) ↔
      IsStrictTotalOrder {x // Descent.inside M.pred q.dom x}
        (fun x y => M.pred q.rel x.val y.val) ∧
      Descent.OnDomain M.pred (Reals M) q.dom q.rel := by
  let M := Tagged.model h
  letI : Nonempty M.N := M.num
  have m := (base_iff h ne).mp b
  rw [wo,lift_valid h ne]
  constructor
  · intro a
    obtain ⟨x⟩ := M.num
    obtain ⟨P,e⟩ := m.existsSet
    exact (Descent.declared_real m _ _).mp (a (fun _ => x) (fun _ => P) (fun _ => e))
  exact fun b _ _ _ => (Descent.declared_real m _ _).mpr b

noncomputable def convention := Tagged.reading base woAll wo Declared.Order.otp

def derives (T : Set Formula) (q : Declared.Order) := proven convention T q

theorem same_code (q : Declared.Order) :
    derives Tagged.Z q ↔ ∃ j, derives (Tagged.T (j+1)) q :=
  Tagged.finite_proof _

theorem full_sup : size convention Tagged.Z = ⨆ j, size convention (Tagged.T (j+1)) :=
  Tagged.supremum _ _ _ _

theorem exact_if {j : ℕ} (a : A convention (Tagged.T (j+1)) (point j))
    (b : B convention (Tagged.T (j+1)) (point j)) :
    size convention (Tagged.T (j+1)) = IBLP.Shift.R (point j) :=
  sharp convention (T:=fun i => Tagged.T (i+1)) j a b

theorem total_if (a : ∀ j, ∃ k, A convention (Tagged.T (k+1)) (point j))
    (b : ∀ k q, derives (Tagged.T (k+1)) q →
      ∃ i, q.otp ≤ IBLP.Shift.R (point i)) :
    size convention Tagged.Z = IBLP.Shift.R IBLP.D :=
  Tagged.reduce _ _ _ _ a b

#print axioms embed_eval
#print axioms base_iff
#print axioms wo_valid
#print axioms same_code
#print axioms full_sup
#print axioms exact_if
#print axioms total_if
end GapStudy.ThreeSort.Arithmetic
