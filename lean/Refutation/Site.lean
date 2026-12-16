import OneYTruth.ACA.Second

/-! A collection of stages with extension maps. No amalgamation, injectivity
or countability is assumed. Truth at a stage is closed under double negation.
Only the action on the objects has to respect units and composition. -/
namespace GapStudy.Refutation
open Function

structure Site where
  W : Type
  Hom : W → W → Type
  unit (w : W) : Hom w w
  comp {w v u : W} : Hom w v → Hom v u → Hom w u

structure Fibre (S : Site) where
  D : S.W → Type
  map {w v : S.W} : S.Hom w v → D w → D v
  one {w : S.W} (x : D w) : map (S.unit w) x = x
  two {w v u : S.W} (f : S.Hom w v) (g : S.Hom v u) (x : D w) :
    map (S.comp f g) x = map g (map f x)

namespace Fibre
attribute [simp] one two
variable {S : Site} {w v u : S.W} (A : Fibre S)

def push (f : S.Hom w v) (ρ : ℕ → A.D w) : ℕ → A.D v := A.map f ∘ ρ

@[simp] theorem push_apply (f : S.Hom w v) (ρ : ℕ → A.D w) (i : ℕ) :
    A.push f ρ i = A.map f (ρ i) := rfl

@[simp] theorem push_unit (ρ : ℕ → A.D w) : A.push (S.unit w) ρ = ρ :=
  funext fun _ => A.one _

@[simp] theorem push_comp (f : S.Hom w v) (g : S.Hom v u) (ρ : ℕ → A.D w) :
    A.push (S.comp f g) ρ = A.push g (A.push f ρ) :=
  funext fun _ => A.two _ _ _

@[simp] theorem push_update (f : S.Hom w v) (ρ : ℕ → A.D w) (i : ℕ) (x : A.D w) :
    A.push f (update ρ i x) = update (A.push f ρ) i (A.map f x) := by
  funext j
  by_cases e : j = i <;> simp [e]

def Dense (P : ∀ {w}, A.D w → Prop) (x : A.D w) : Prop :=
  ∀ ⦃v⦄ (f : S.Hom w v), ∃ u, ∃ g : S.Hom v u, P (A.map (S.comp f g) x)

def Stable (P : ∀ {w}, A.D w → Prop) : Prop :=
  ∀ ⦃w v⦄ (f : S.Hom w v) {x}, P x → P (A.map f x)

def Regular (P : ∀ {w}, A.D w → Prop) : Prop :=
  ∀ ⦃w⦄ (x : A.D w), A.Dense (@P) x → P x

theorem dense_stable (P : ∀ {w}, A.D w → Prop) : A.Stable (fun {_} x => A.Dense (@P) x) := by
  intro w v f x e u g
  obtain ⟨z,h,b⟩ := e (S.comp f g)
  exact ⟨z,h,by simpa only [two] using b⟩

theorem dense_regular (P : ∀ {w}, A.D w → Prop) : A.Regular (fun {_} x => A.Dense (@P) x) := by
  intro w x e u g
  obtain ⟨z,h,b⟩ := e g
  obtain ⟨t,k,c⟩ := b (S.unit z)
  exact ⟨t,S.comp h k,by simpa only [two,one] using c⟩

def pair (B : Fibre S) : Fibre S where
  D w := A.D w × B.D w
  map f x := ⟨A.map f x.1,B.map f x.2⟩
  one := by intro w x; simp
  two := by intro w v u f g x; simp

def arrow (J : Type) : Fibre S where
  D w := J → A.D w
  map f x := A.map f ∘ x
  one := by intro w x; funext j; exact A.one _
  two := by intro w v u f g x; funext j; exact A.two _ _ _

end Fibre

structure Language {S : Site} (A : Fibre S) where
  same {w} : A.D w → A.D w → Prop
  rel {w} : ℕ → A.D w → A.D w → Prop
  equiv (w) : Equivalence (same (w:=w))
  cong {w} (r) {x x' y y' : A.D w} : same x x' → same y y' → (rel r x y ↔ rel r x' y')
  incE {w v} (f : S.Hom w v) {x y} :
    same x y → same (A.map f x) (A.map f y)
  incR {w v} (f : S.Hom w v) {r x y} :
    rel r x y → rel r (A.map f x) (A.map f y)
  regE {w} (x y : A.D w) :
    (∀ ⦃v⦄ (f : S.Hom w v), ∃ u, ∃ g : S.Hom v u,
      same (A.map (S.comp f g) x) (A.map (S.comp f g) y)) → same x y
  regR {w} (r) (x y : A.D w) :
    (∀ ⦃v⦄ (f : S.Hom w v), ∃ u, ∃ g : S.Hom v u,
      rel r (A.map (S.comp f g) x) (A.map (S.comp f g) y)) → rel r x y

end GapStudy.Refutation
