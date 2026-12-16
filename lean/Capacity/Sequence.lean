import Refutation.Site

/-! Pass from finite positions to sequences whose available lengths tend
to infinity with a specified lower bound. A map may pass to a later
coordinate before applying an ordinary extension at that coordinate. -/
namespace GapStudy.Refutation

structure Scale where
  G : Site
  pay : G.W → ℕ

namespace Scale
variable (C : Scale)
structure Seq where
  atN : ℕ → C.G.W
  enough (n : ℕ) : n ≤ C.pay (atN n)

structure Arrow (x y : C.Seq) where
  ix : ℕ → ℕ
  le (n : ℕ) : n ≤ ix n
  app (n : ℕ) : C.G.Hom (x.atN (ix n)) (y.atN n)

variable {C} {x y z : C.Seq}

def unit (x : C.Seq) : C.Arrow x x :=
  ⟨id,fun _ => Nat.le_refl _,fun _ => C.G.unit _⟩

def thenMap (f : C.Arrow x y) (g : C.Arrow y z) : C.Arrow x z :=
  ⟨f.ix ∘ g.ix,fun i => Nat.le_trans (g.le i) (f.le _),
    fun i => C.G.comp (f.app (g.ix i)) (g.app i)⟩

variable (C)
abbrev site : Site where
  W := C.Seq
  Hom := C.Arrow
  unit := unit
  comp := thenMap

def shift (x : C.Seq) (k : ℕ → ℕ) (h : ∀ n, n ≤ k n) : C.Seq :=
  ⟨x.atN ∘ k,fun n => (h n).trans (x.enough _)⟩

def sub (x : C.Seq) (k : ℕ → ℕ) (h : ∀ n, n ≤ k n) :
    C.Arrow x (C.shift x k h) := ⟨k,h,fun _ => C.G.unit _⟩

abbrev Stream (A : Fibre C.G) (x : C.Seq) := ∀ i, A.D (x.atN i)

def along (A : Fibre C.G) (f : C.Arrow x y) (a : C.Stream A x) :
    C.Stream A y := fun i => A.map (f.app i) (a (f.ix i))

abbrev lift (A : Fibre C.G) : Fibre C.site where
  D := C.Stream A
  map := C.along A
  one := by intro x a; funext i;exact A.one _
  two := by intro x y z f g a; funext i;exact A.two _ _ _

@[simp] theorem along_unit (A : Fibre C.G) (a : C.Stream A x) :
    C.along A (unit x) a = a := (C.lift A).one a

@[simp] theorem along_comp (A : Fibre C.G) (f : C.Arrow x y) (g : C.Arrow y z) (a : C.Stream A x) :
    C.along A (thenMap f g) a = C.along A g (C.along A f a) := (C.lift A).two f g a

@[simp] theorem along_sub (A : Fibre C.G) (a : C.Stream A x) (k : ℕ → ℕ)
    (h : ∀ n, n ≤ k n) (i : ℕ) : C.along A (C.sub x k h) a i = a (k i) :=
  A.one _

theorem build (P : ∀ ⦃i : ℕ⦄ ⦃u⦄, C.G.Hom (x.atN i) u → Prop)
    (h : ∀ n, ∃ i, n ≤ i ∧ ∃ u, C.pay u ≥ n ∧ ∃ f : C.G.Hom (x.atN i) u, P f) :
    ∃ y, ∃ f : C.Arrow x y, ∀ i, P (f.app i) := by
  choose k l u e f t using h
  exact ⟨⟨u,e⟩,⟨k,l,f⟩,t⟩

theorem uniform (P : ∀ ⦃i : ℕ⦄ ⦃u⦄, C.G.Hom (x.atN i) u → Prop)
    (h : ∀ ⦃y⦄ (f : C.Arrow x y), ¬ ∀ i, P (f.app i)) :
    ∃ b, ∀ i, b ≤ i → ∀ ⦃u⦄ (f : C.G.Hom (x.atN i) u), b ≤ C.pay u → ¬ P f := by
  by_contra a
  apply (show ¬∃ y, ∃ f : C.Arrow x y, ∀ i, P (f.app i) by
    rintro ⟨_,f,p⟩;exact h f p)
  apply C.build
  intro n
  by_contra e
  exact a ⟨n,fun i b u f d p => e ⟨i,b,u,d,f,p⟩⟩

theorem uniformly (P : ∀ ⦃i : ℕ⦄ ⦃u⦄, C.G.Hom (x.atN i) u → Prop)
    (h : ∀ ⦃y⦄ (f : C.Arrow x y), (∀ i, ¬P (f.app i)) → False) :
    ∃ b, ∀ i, b ≤ i → ∀ ⦃u⦄ (f : C.G.Hom (x.atN i) u), b ≤ C.pay u → P f := by
  obtain ⟨b,a⟩ := C.uniform (x:=x) (fun {_ _} f => ¬ P f) h
  exact ⟨b,fun i l _ f g => Classical.byContradiction (a i l f g)⟩

#print axioms uniform
end Scale
end GapStudy.Refutation
