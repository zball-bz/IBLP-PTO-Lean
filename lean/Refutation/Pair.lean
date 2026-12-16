import Refutation.Site

/-! Binary predicates on two fibres. To interpret family membership,
first one may saturate the real argument by equality at all extensions. -/
namespace GapStudy.Refutation
variable {S : Site}

structure Binary (A B : Fibre S) where
  app {w} : A.D w → B.D w → Prop
  keep {w v} (f : S.Hom w v) {x y} : app x y → app (A.map f x) (B.map f y)
  reg {w} (x : A.D w) (y : B.D w) :
    (∀ ⦃v⦄ (f : S.Hom w v), ∃ u, ∃ g : S.Hom v u,
      app (A.map (S.comp f g) x) (B.map (S.comp f g) y)) → app x y

namespace Binary
variable {A B C : Fibre S} {w v : S.W} (K : Binary A B)

theorem reg' {x : A.D w} {y : B.D w}
    (h : ∀ ⦃v⦄ (f : S.Hom w v), ∃ u, ∃ g : S.Hom v u,
      K.app (A.map g (A.map f x)) (B.map g (B.map f y))) : K.app x y := by
  apply K.reg
  simpa only [Fibre.two] using h

def ext (K : Binary A B) : Binary B B where
  app {w} x y := ∀ ⦃v⦄ (f : S.Hom w v) (z : A.D v),
    K.app z (B.map f x) ↔ K.app z (B.map f y)
  keep := by
    intro w v f x y a u g z
    simpa only [Fibre.two] using a (S.comp f g) z
  reg := by
    intro w x y e v f z
    constructor
    · intro h
      apply K.reg'
      intro u g
      obtain ⟨t,k,a⟩ := e (S.comp f g)
      have d := a (S.unit t) (A.map k (A.map g z))
      simp only [Fibre.one,Fibre.two] at d
      exact ⟨t,k,d.mp (K.keep k (K.keep g h))⟩
    intro h
    apply K.reg'
    intro u g
    obtain ⟨t,k,a⟩ := e (S.comp f g)
    have d := a (S.unit t) (A.map k (A.map g z))
    simp only [Fibre.one,Fibre.two] at d
    exact ⟨t,k,d.mpr (K.keep k (K.keep g h))⟩

theorem equivalence (w : S.W) : Equivalence (K.ext.app (w:=w)) where
  refl _ := fun _ _ _ => Iff.rfl
  symm h := fun _ f z => (h f z).symm
  trans a b := fun _ f z => (a f z).trans (b f z)

theorem iff {x y : B.D w} (e : K.ext.app x y) (z : A.D w) :
    K.app z x ↔ K.app z y := by
  simpa only [Fibre.one] using e (S.unit w) z

/-- Saturation is performed before taking the extensional quotient.
A name for a real need not be unique. -/
def sat (T : Binary B C) : Binary B C where
  app {w} x y := ∀ ⦃v⦄ (f : S.Hom w v), ∃ u, ∃ g : S.Hom v u, ∃ z : B.D u,
    K.ext.app (B.map (S.comp f g) x) z ∧ T.app z (C.map (S.comp f g) y)
  keep := by
    intro w v f x y a u g
    obtain ⟨t,k,z,h⟩ := a (S.comp f g)
    exact ⟨t,k,z,by simpa only [Fibre.two] using h⟩
  reg := by
    intro w x y e v f
    obtain ⟨u,g,a⟩ := e f
    obtain ⟨t,k,z,b⟩ := a (S.unit u)
    exact ⟨t,S.comp g k,z,by simpa only [Fibre.one,Fibre.two] using b⟩

variable (T : Binary B C)

theorem sat_of {x z : B.D w} {y : C.D w} (e : K.ext.app x z) (h : T.app z y) :
    (K.sat T).app x y := by
  intro v f
  exact ⟨v,S.unit v,B.map f z,by simpa only [Fibre.two,Fibre.one] using And.intro (K.ext.keep f e) (T.keep f h)⟩

theorem sat_cong {x y : B.D w} (e : K.ext.app x y) (z : C.D w) :
    (K.sat T).app x z ↔ (K.sat T).app y z := by
  have dir {x y : B.D w} (a : K.ext.app x y) (b : (K.sat T).app y z) : (K.sat T).app x z := by
    intro v f
    obtain ⟨u,g,t,c,d⟩ := b f
    exact ⟨u,g,t,(K.equivalence u).trans (K.ext.keep _ a) c,d⟩
  exact ⟨dir ((K.equivalence _).symm e),dir e⟩

end Binary

structure Worlds (S : Site) where
  N : Fibre S
  R : Fibre S
  F : Fibre S
  num (w) : Nonempty (N.D w)
  real (w) : Nonempty (R.D w)
  fam (w) : Nonempty (F.D w)
  eqN : Binary N N
  pred : ℕ → Binary N N
  lower : Binary N R
  raw : Binary R F
  equiv (w) : Equivalence (eqN.app (w:=w))
  compatible {w} (r) {x x' y y' : N.D w} :
    eqN.app x x' → eqN.app y y' → ((pred r).app x y ↔ (pred r).app x' y')
  agrees {w} {x x' : N.D w} (r : R.D w) :
    eqN.app x x' → (lower.app x r ↔ lower.app x' r)

namespace Worlds
variable (M : Worlds S)
def upper := M.lower.sat M.raw
def eqR := M.lower.ext
def eqF := M.upper.ext

end Worlds
end GapStudy.Refutation
