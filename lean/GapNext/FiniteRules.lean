import GapNext.CeilingSet

/-! A finite list of operations on variable assignments. It will recover the separation schemes by induction on external formulas, without requiring an end-stage truth set. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Tables

def Cross (V : ℕ → U → U → Prop) (a b d : U) :=
  ∀ z, Mem V z d ↔ ∃ x, Mem V x a ∧ ∃ y, Mem V y b ∧ Graph.Pair V z x y

def Push (V : ℕ → U → U → Prop) (a b f g : U) :=
  ∀ x, Mem V x a → ∀ y, Mem V y b → ∀ z, Graph.Pair V z x y → ∀ w, Mem V w b →
    (Graph.Entry V g z w ↔ Graph.Entry V f x w)

def Last (V : ℕ → U → U → Prop) (a b g : U) :=
  ∀ x, Mem V x a → ∀ y, Mem V y b → ∀ z, Graph.Pair V z x y → ∀ w, Mem V w b →
    (Graph.Entry V g z w ↔ w=y)

def Test (V : ℕ → U → U → Prop) (R : U → U → Prop) (b f g x : U) :=
  ∃ y, Mem V y b ∧ ∃ z, Mem V z b ∧ Graph.Entry V f x y ∧ Graph.Entry V g x z ∧ R y z

def Filter (V : ℕ → U → U → Prop) (a : U) (P : U → Prop) :=
  ∃ d, ∀ x, Mem V x d ↔ Mem V x a ∧ P x

structure Algebra (V : ℕ → U → U → Prop) : Prop where
  couple : ∀ x y, ∃ z, Graph.Pair V z x y
  cross : ∀ a b, ∃ d, Cross V a b d
  identity : ∀ a b, ∃ f, ∀ x, Mem V x a → ∀ y, Mem V y b → (Graph.Entry V f x y ↔ y=x)
  const : ∀ a b c, ∃ f, ∀ x, Mem V x a → ∀ y, Mem V y b → (Graph.Entry V f x y ↔ y=c)
  push : ∀ a b f, ∃ g, Push V a b f g
  last : ∀ a b, ∃ g, Last V a b g
  equal : ∀ a b f g, Filter V a (Test V Eq b f g)
  belongs : ∀ a b f g, Filter V a (Test V (Mem V) b f g)
  proj : ∀ a b f, Filter V a (fun x => ∃ y, Mem V y b ∧ Graph.Entry V f x y)
  minus : ∀ a b, Filter V a (fun x => ¬Mem V x b)
  meet : ∀ a b, Filter V a (fun x => Mem V x b)
  cover : ∀ x y, ∃ b, Head.Trans V b ∧ Mem V x b ∧ Mem V y b

def Total (V : ℕ → U → U → Prop) (a b f : U) :=
  ∀ x, Mem V x a → ∃ y, Mem V y b ∧ ∀ t, Mem V t b → (Graph.Entry V f x t ↔ t=y)

structure Collect (V : ℕ → U → U → Prop) : Prop where
  subset : ∀ b, V 3 b b → ∀ a, Mem V a b → ∀ x, PacketTower.Below V x a → Mem V x b
  image : ∀ b, V 3 b b → ∀ a, Mem V a b → ∀ f, Total V a b f →
    ∃ d, Mem V d b ∧ ∀ y, Mem V y d ↔ Mem V y b ∧ ∃ x, Mem V x a ∧ Graph.Entry V f x y

def Codes (V : ℕ → U → U → Prop) (a b : U) (f : U → U) :=
  ∃ g, ∀ x, Mem V x a → ∀ y, Mem V y b → (Graph.Entry V g x y ↔ y=f x)

structure Context (V : ℕ → U → U → Prop) (a b : U) (σ : ℕ → U → U) : Prop where
  range : ∀ i x, Mem V x a → Mem V (σ i x) b
  coded : ∀ i, Codes V a b (σ i)

namespace Algebra
variable (A : Algebra V)
include A

omit A in
theorem relation {σ : ℕ → U → U} (C : Context V a b σ) {i j : ℕ}
    (R : U → U → Prop) (h : ∀ a b f g, Filter V a (Test V R b f g)) :
    Filter V a (fun x => R (σ i x) (σ j x)) := by
  obtain ⟨f,u⟩ := C.coded i
  obtain ⟨g,v⟩ := C.coded j
  obtain ⟨d,e⟩ := h a b f g
  refine ⟨d,fun x => (e x).trans (and_congr_right fun z => ?_)⟩
  constructor
  · rintro ⟨y,l,w,r,p,q,t⟩
    rwa [←(u _ z _ l).mp p,←(v _ z _ r).mp q]
  intro t
  exact ⟨_,C.range i x z,_,C.range j x z,(u _ z _ (C.range i x z)).mpr rfl,
    (v _ z _ (C.range j x z)).mpr rfl,t⟩

theorem pair_mem (s : Cross V a b d) (hx : Mem V x a) (hy : Mem V y b) :
    ∃ z, Mem V z d ∧ Graph.Pair V z x y := by
  obtain ⟨z,f⟩ := A.couple x y
  exact ⟨z,(s z).mpr ⟨x,hx,y,hy,f⟩,f⟩
end Algebra
end Tables
end GapStudy.GapNext.Ceiling
