import OneYTruth.Gap.Rank

/-!
# Selecting a least clock without assuming induction on the index sort

A second, strictly guarded truth bit in the first recursion table
forces a nonempty column to have a first hit. The carrier O is only
linearly ordered. The input code carries induction on its own domain.
-/
namespace OmegaY.PTO.Gap.Comp.Compact.FirstHit
open OmegaY.PTO.Gap.Rank
variable {O X : Type} [LinearOrder O] [LinearOrder X]

theorem least {B M : O → Prop}
    (mark : ∀ a, M a ↔ B a ∧ ∀ b, b<a → ¬M b)
    (h : ∃ a, B a) : ∃ a, B a ∧ ∀ b, B b → a≤b := by
  have pick (u) (bu : B u) : ∃ b, b ≤ u ∧ M b := by
    by_cases x : ∃ b, b < u ∧ M b
    · obtain ⟨b,p,m⟩ := x;exact ⟨b,p.le,m⟩
    exact ⟨u,le_rfl,(mark _).mpr ⟨bu,fun b l m => x ⟨b,l,m⟩⟩⟩
  obtain ⟨u,e⟩ := h
  obtain ⟨a,_,m⟩ := pick _ e
  obtain ⟨b,l⟩ := (mark a).mp m
  refine ⟨a,b,fun v hv => ?_⟩
  obtain ⟨w,wv,hit⟩ := pick _ hv
  exact (le_of_not_gt (fun d => l w d hit)).trans wv

def prior (R : O → WithTop X → Prop) (a : O) (x : WithTop X) :=
  ∀ y, y<x → ∃ b, b<a ∧ R b y

structure Clock (X O : Type) [LinearOrder X] [LinearOrder O] where
  R : O → WithTop X → Prop
  M : O → WithTop X → Prop
  read : ∀ a x, R a x ↔ prior R a x
  mark : ∀ a x, M a x ↔ prior R a x ∧ ∀ b, b<a → ¬ M b x
  default : O
  bound : ∀ t : WithTop X,
    (∀ u : X, ∃ b, ↑u < t → R b u) →
      ∃ a, ∀ u : X, ∃ b, b < a ∧ (↑u < t → R b u)
  totalInd : Induct (fun t => ∃ a, R a t)
  filledInd : Induct (Filled R)

def Clock.code (d : Clock X O) : Code X O where
  R := d.R
  rule := d.read
  default := d.default
  bound := d.bound
  minimum t := least (M:=fun b => d.M b t) (B:=fun b => d.R b t) (fun a => by
    rw [d.mark,d.read])
  totalInd := d.totalInd
  filledInd := d.filledInd

theorem marked_iff (d : Clock X O) (a : O) (x : WithTop X) :
    d.M a x ↔ d.code.rank x = a := by
  have u := d.code.least x
  have h : d.M (d.code.rank x) x := by
    apply (d.mark _ _).mpr
    refine ⟨(d.read _ _).mp u.1,?_⟩
    intro b e m
    exact e.not_ge (u.2 _ ((d.read _ _).mpr ((d.mark _ _).mp m).1))
  refine ⟨fun p => ?_,fun e => e ▸ h⟩
  have z := (d.mark _ _).mp p
  exact le_antisymm (u.2 _ ((d.read _ _).mpr z.1))
    (le_of_not_gt (fun l => z.2 _ l h))

theorem marked_segment (d : Clock X O) (a b : O) (x : WithTop X) (p : d.M a x) :
    b<a ↔ ∃ y, y<x ∧ d.M b y := by
  simp only [marked_iff] at p ⊢
  rw [←p]
  exact d.code.initial x b

#print axioms least
#print axioms Clock.code
#print axioms marked_segment
end OmegaY.PTO.Gap.Comp.Compact.FirstHit
