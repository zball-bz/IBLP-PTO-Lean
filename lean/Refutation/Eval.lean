import Refutation.Pair
import ThreeSort.Syntax

/-! Environments, also used at a single finite diagram. -/
namespace GapStudy.Refutation
open ThreeSort
structure Vec (N R F : Type) where
  n : ℕ → N
  r : ℕ → R
  c : ℕ → F

namespace Vec
variable {N R F P Q G : Type}
def map (a : Vec N R F) (f : N → P) (g : R → Q) (h : F → G) : Vec P Q G :=
  ⟨f ∘ a.n,g ∘ a.r,h ∘ a.c⟩

def number (a : Vec N R F) (x : N) : Vec N R F := {a with n := cons a.n x}
def real (a : Vec N R F) (x : R) : Vec N R F := {a with r := cons a.r x}
def fam (a : Vec N R F) (x : F) : Vec N R F := {a with c := cons a.c x}

@[simp] theorem after {J K : Type} (a : ℕ → J) (x : J) (f : J → K) :
    f ∘ cons a x = cons (f ∘ a) (f x) := by funext i; cases i <;> rfl

end Vec
namespace Worlds
variable {S : Site} (M : Worlds S) {w v u : S.W}

abbrev Args (w : S.W) := Vec (M.N.D w) (M.R.D w) (M.F.D w)
def move (f : S.Hom w v) (a : M.Args w) : M.Args v :=
  a.map (M.N.map f) (M.R.map f) (M.F.map f)

@[simp] theorem move_n (f : S.Hom w v) (a : M.Args w) (i : ℕ) :
    (M.move f a).n i = M.N.map f (a.n i) := rfl
@[simp] theorem move_r (f : S.Hom w v) (a : M.Args w) (i : ℕ) :
    (M.move f a).r i = M.R.map f (a.r i) := rfl
@[simp] theorem move_c (f : S.Hom w v) (a : M.Args w) (i : ℕ) :
    (M.move f a).c i = M.F.map f (a.c i) := rfl

@[simp] theorem move_unit (a : M.Args w) : M.move (S.unit w) a = a := by
  have e (A : Fibre S) : A.map (S.unit w) = id := funext fun _ => A.one _
  simp [move,Vec.map,e]

@[simp] theorem move_comp (f : S.Hom w v) (g : S.Hom v u) (a : M.Args w) :
    M.move (S.comp f g) a = M.move g (M.move f a) := by
  have e (A : Fibre S) : A.map (S.comp f g) = A.map g ∘ A.map f := funext fun _ => A.two _ _ _
  simp [move,Vec.map,e,Function.comp_assoc]

@[simp] theorem move_number (f : S.Hom w v) (a : M.Args w) (x : M.N.D w) :
    M.move f (a.number x) = (M.move f a).number (M.N.map f x) := by
  simp [move,Vec.map,Vec.number]
@[simp] theorem move_real (f : S.Hom w v) (a : M.Args w) (x : M.R.D w) :
    M.move f (a.real x) = (M.move f a).real (M.R.map f x) := by
  simp [move,Vec.map,Vec.real]
@[simp] theorem move_fam (f : S.Hom w v) (a : M.Args w) (x : M.F.D w) :
    M.move f (a.fam x) = (M.move f a).fam (M.F.map f x) := by
  simp [move,Vec.map,Vec.fam]

def vec : Fibre S where
  D := M.Args
  map := M.move
  one := M.move_unit
  two := M.move_comp

/-- The parameter U distinguishes a raw predicate from its saturation. -/
def low (U : Binary M.R M.F) {w : S.W} (a : M.Args w) : Low → Prop
  | .eq i j => M.eqN.app (a.n i) (a.n j)
  | .rel r i j => (M.pred r).app (a.n i) (a.n j)
  | .mem i j => M.lower.app (a.n i) (a.r j)
  | .elem i j => U.app (a.r i) (a.c j)
  | .neg p => ∀ ⦃v⦄ (f : S.Hom w v), ¬ low U (M.move f a) p
  | .and p q => low U a p ∧ low U a q
  | .all .num p => ∀ ⦃v⦄ (f : S.Hom w v) (x : M.N.D v), low U ((M.move f a).number x) p
  | .all .real p => ∀ ⦃v⦄ (f : S.Hom w v) (x : M.R.D v), low U ((M.move f a).real x) p

def full {w : S.W} (a : M.Args w) : Full → Prop
  | .low p => M.low M.upper a p
  | .neg p => ∀ ⦃v⦄ (f : S.Hom w v), ¬ full (M.move f a) p
  | .and p q => full a p ∧ full a q
  | .all .num p => ∀ ⦃v⦄ (f : S.Hom w v) (x : M.N.D v), full ((M.move f a).number x) p
  | .all .real p => ∀ ⦃v⦄ (f : S.Hom w v) (x : M.R.D v), full ((M.move f a).real x) p
  | .allF p => ∀ ⦃v⦄ (f : S.Hom w v) (x : M.F.D v), full ((M.move f a).fam x) p

end Worlds
end GapStudy.Refutation
