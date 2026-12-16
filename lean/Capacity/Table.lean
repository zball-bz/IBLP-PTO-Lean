import Capacity.Eventual
import Refutation.Eval
import OneYTruth.ACA.Enumeration

namespace GapStudy.Refutation
open OneY.PairPTO.ACA
namespace Scale
variable {C : Scale}

structure Table (C : Scale) (A B : Fibre C.G) where
  has ⦃w⦄ : A.D w → B.D w → Prop
  keep ⦃w v⦄ (f : C.G.Hom w v) {a b} : has a b → has (A.map f a) (B.map f b)

namespace Table
variable {A B : Fibre C.G} (K : Table C A B) {x y : C.Seq} {a : C.Stream A x} {b : C.Stream B x}

def seen (a : C.Stream A x) (b : C.Stream B x) := ∀ i, K.has (a i) (b i)

theorem push (h : K.seen a b) (f : C.Arrow x y) :
    K.seen (C.along A f a) (C.along B f b) := fun i => K.keep (f.app i) (h _)

def read : Binary (C.lift A) (C.lift B) where
  app {x} a b := ∀ ⦃y⦄ (f : C.Arrow x y), ∃ z, ∃ g : C.Arrow y z,
    K.seen (C.along A (thenMap f g) a) (C.along B (thenMap f g) b)
  keep := by
    intro x y f a b h z g
    obtain ⟨t,k,c⟩ := h (thenMap f g)
    exact ⟨t,k,by simpa only [along_comp] using c⟩
  reg := by
    intro x a b h y f
    obtain ⟨z,g,c⟩ := h f
    obtain ⟨u,k,d⟩ := c (unit z)
    exact ⟨u,thenMap g k,by simpa only [along_comp,along_unit] using d⟩

theorem reveal (h : K.read.app a b) :
    ∃ y, ∃ f : C.Arrow x y, K.seen (C.along A f a) (C.along B f b) := by
  obtain ⟨y,f,e⟩ := h (unit x)
  exact ⟨y,f,by simpa only [along_comp,along_unit] using e⟩

theorem of_seen (h : K.seen a b) : K.read.app a b :=
  fun y f => ⟨y,unit _,K.push h (thenMap f (unit y))⟩

theorem of_late (h : Late fun i => K.has (a i) (b i)) : K.read.app a b := by
  intro y f
  obtain ⟨n,p⟩ := h
  let k := fun i => max i n
  let g := C.sub y k (fun _ => Nat.le_max_left _ _)
  refine ⟨_,g,fun i => K.keep _ (p _ ?_)⟩
  exact (Nat.le_max_right i n).trans (f.le (k i))

theorem regular (h : ∀ ⦃y⦄ (f : C.Arrow x y), ∃ z, ∃ g : C.Arrow y z,
    K.seen (C.along A g (C.along A f a)) (C.along B g (C.along B f b))) :
    K.read.app a b := by
  intro y f
  obtain ⟨z,g,d⟩ := h f
  exact ⟨z,g,by rwa [along_comp,along_comp]⟩

end Table

theorem number_agree {R : Fibre C.G} (K : Table C C.num R) {x : C.Seq}
    {a a' : C.Stream C.num x} (r : C.Stream R x) (t : (C.compare Eq).app a a') :
    K.read.app a r ↔ K.read.app a' r := by
  have s {l d : C.Stream C.num x} (e : (C.compare Eq).app l d)
      (h : K.read.app l r) : K.read.app d r := by
    apply K.read.reg
    intro y f
    obtain ⟨z,g,u⟩ := h f
    refine ⟨z,g,K.of_late ?_⟩
    obtain ⟨b,j⟩ := e
    exact ⟨b,fun i a => by
      change K.has (w:=z.atN i) (d ((thenMap f g).ix i)) _
      rw [← j _ (a.trans ((thenMap f g).le i))]
      exact u i⟩
  exact ⟨s t,s ((C.compare_equiv x).symm t)⟩

end Scale
open Scale

structure Ledger (C : Scale) where
  R : Fibre C.G
  F : Fibre C.G
  real (w) : Nonempty (R.D w)
  fam (w) : Nonempty (F.D w)
  lower : C.Table C.num R
  upper : C.Table R F

namespace Ledger
variable {C : Scale} (L : Ledger C) {x y : C.Seq}

abbrev view : Worlds C.site where
  N := C.numbers
  R := C.lift L.R
  F := C.lift L.F
  num _ := ⟨fun _ => 0⟩
  real x := ⟨fun i => Classical.choice (L.real (x.atN i))⟩
  fam x := ⟨fun i => Classical.choice (L.fam (x.atN i))⟩
  eqN := C.compare Eq
  pred k := C.compare (standard k)
  lower := L.lower.read
  raw := L.upper.read
  equiv := C.compare_equiv
  compatible := fun k => C.compare_cong (standard k)
  agrees := number_agree L.lower

abbrev Args (w : C.G.W) := Vec ℕ (L.R.D w) (L.F.D w)
def move {w v : C.G.W} (f : C.G.Hom w v) (a : L.Args w) : L.Args v :=
  a.map id (L.R.map f) (L.F.map f)

abbrev args : Fibre C.G where
  D := L.Args
  map := L.move
  one := by
    intro w a
    have e (A : Fibre C.G) : A.map (C.G.unit w) = id := funext fun _ => A.one _
    simp [move,Vec.map,e]
  two := by
    intro w v u f g a
    have e (A : Fibre C.G) : A.map (C.G.comp f g) = A.map g ∘ A.map f := funext fun _ => A.two _ _ _
    simp [move,Vec.map,e,Function.comp_assoc]

abbrev Names (x : C.Seq) := L.view.Args x
def row (a : L.Names x) : C.Stream L.args x :=
  fun i => ⟨fun j => a.n j i,fun j => a.r j i,fun j => a.c j i⟩

@[simp] theorem row_move (f : C.Arrow x y) (a : L.Names x) :
    L.row (L.view.move f a) = C.along L.args f (L.row a) := rfl

@[simp] theorem row_number (a : L.Names x) (z : ℕ → ℕ) (i : ℕ) :
    L.row (a.number z) i = (L.row a i).number (z i) := by
  have t : (fun j => ThreeSort.cons a.n z j i) = ThreeSort.cons (fun j => a.n j i) (z i) := by
    funext j;cases j <;> rfl
  exact congrArg (fun b => Vec.mk b (L.row a i).r (L.row a i).c) t

@[simp] theorem row_real (a : L.Names x) (z : C.Stream L.R x) (i : ℕ) :
    L.row (a.real z) i = (L.row a i).real (z i) := by
  have t : (fun j => ThreeSort.cons a.r z j i) = ThreeSort.cons (fun j => a.r j i) (z i) := by
    funext j;cases j <;> rfl
  exact congrArg (fun b => Vec.mk (L.row a i).n b (L.row a i).c) t

end Ledger
end GapStudy.Refutation
