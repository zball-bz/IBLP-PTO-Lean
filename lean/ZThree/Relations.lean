import ZThree.Pairing

/-! Family comprehension for binary predicates, and the form of
induction over an admitted relation needed for local tables. -/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {b : Bool} {i j : ℕ}

def Unary (P : M.R → Prop) : Prop :=
  ∀ {X : Type} {Γ : Ctx M X} {x}, Term Γ.real x → Simple Γ (fun w => P (x w))

def Binary (P : M.R → M.R → Prop) : Prop :=
  ∀ {X : Type} {Γ : Ctx M X} {x y}, Term Γ.real x → Term Γ.real y →
    Simple Γ (fun w => P (x w) (y w))

def BinaryAt (b : Bool) (i : ℕ) (P : M.R → M.R → Prop) : Prop :=
  ∀ {X : Type} {Γ : Ctx M X} {x y}, Term Γ.real x → Term Γ.real y →
    Def b i Γ (fun w => P (x w) (y w))

variable {P Q : M.R → Prop} {E : M.R → M.R → Prop}

theorem unary_family (l : LowCA M) (p : Unary (M:=M) P) :
    ∃ F, ∀ x, M.upper x F ↔ P x :=
  Simple.realizeR l (p (realId M))

theorem binary_family (B : Ground M) (p : Binary (M:=M) E) :
    ∃ F : M.F, ∀ x y, B.edge F x y ↔ E x y := by
  have q : Simple (realCtx M) (fun z => ∃ x y, B.pair x y = z ∧ E x y) := by
    refine exR ?_
    intro X Γ π m x a
    refine exR ?_
    intro Y Δ ρ l y b
    exact (B.pair_def (l.real a) b ((m.trans l).real (realId M))).and (p (l.real a) b)
  obtain ⟨F,t⟩ := q.realizeR B.low
  refine ⟨F,fun x y => (t _).trans ?_⟩
  constructor
  · rintro ⟨u,v,e,d⟩
    obtain ⟨rfl,rfl⟩ := B.pair_eq e
    exact d
  exact fun d => ⟨_,_,rfl,d⟩

theorem positive_family (B : Ground M) (t : LevelCA M (i+1))
    (p : BinaryAt (M:=M) false (i+1) E) :
    ∃ F : M.F, ∀ x y, B.edge F x y ↔ E x y := by
  have q : Exist (i+1) (realCtx M) (fun z => ∃ x y, B.pair x y = z ∧ E x y) := by
    refine sigR t.low.singles ?_
    intro X Γ π m x a
    refine sigR t.low.singles ?_
    intro Y Δ ρ l y b
    exact ((B.pair_def (l.real a) b ((m.trans l).real (realId M))).toDef _ _).and (p (l.real a) b)
  obtain ⟨F,g⟩ := q.realizeR t
  refine ⟨F,fun x y => (g _).trans ?_⟩
  constructor
  · rintro ⟨u,v,e,d⟩
    obtain ⟨rfl,rfl⟩ := B.pair_eq e
    exact d
  exact fun d => ⟨_,_,rfl,d⟩

theorem ranked_family (B : Ground M) (t : LevelCA M i)
    (p : BinaryAt (M:=M) b i E) :
    ∃ F : M.F, ∀ x y, B.edge F x y ↔ E x y := by
  cases i with
  | zero => exact binary_family B (fun x y => zero.mp (p x y))
  | succ i =>
    cases b with
    | false => exact positive_family B t p
    | true =>
      obtain ⟨F,g⟩ := positive_family B t (E:=fun x y => ¬ E x y)
        (fun x y => (p x y).neg)
      exact binary_family B (fun x y => (B.edge_def (Term.const F) x y).neg.congr
        fun _ => (not_congr (g _ _)).trans not_not)

def InternalWF (M : Model) (P : M.R → Prop) (E : M.R → M.R → Prop) :=
  ∀ F, (∃ x, P x ∧ M.upper x F) →
    ∃ x, P x ∧ M.upper x F ∧ ∀ y, P y → E y x → ¬ M.upper y F

theorem InternalWF.no_self (w : InternalWF M P E) (s : Singles M) {x : M.R} (a : P x) :
    ¬ E x x := by
  obtain ⟨F,t⟩ := s.reals x
  obtain ⟨u,_,j,l⟩ := w F ⟨x,a,(t x).mpr rfl⟩
  obtain rfl := (t u).mp j
  exact fun h => l _ a h j

theorem InternalWF.strong (w : InternalWF M P E) (t : LevelCA M i)
    (d : Def b i (realCtx M) Q)
    (step : ∀ x, P x → (∀ y, P y → E y x → Q y) → Q x) :
    ∀ x, P x → Q x := by
  obtain ⟨F,f⟩ := d.neg.realizeR t
  intro x a
  by_contra n
  obtain ⟨u,v,r,l⟩ := w F ⟨x,a,(f x).mpr n⟩
  exact (f u).mp r (step u v fun y h b => not_not.mp fun q => l y h b ((f _).mpr q))

theorem InternalWF.simple (w : InternalWF M P E) (t : LowCA M)
    (d : Simple (realCtx M) Q)
    (step : ∀ x, P x → (∀ y, P y → E y x → Q y) → Q x) :
    ∀ x, P x → Q x :=
  w.strong (zero_iff.mpr t) (d.toDef true 0) step

#print axioms ranked_family
#print axioms InternalWF.strong
end GapStudy.ThreeSort.Local
