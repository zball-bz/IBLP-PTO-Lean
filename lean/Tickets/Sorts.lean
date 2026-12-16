import Capacity.Bound

/-! Four kinds of positive record at a finite position. Public
membership carries only the predicate and the argument. Reading
its definition additionally requires a matching declaration. -/
namespace GapStudy.Refutation
open Scale ThreeSort
variable {C : Scale}

structure Supplies (C : Scale) where
  R : Fibre C.G
  F : Fibre C.G
  M : Fibre C.G
  real (w) : Nonempty (R.D w)
  fam (w) : Nonempty (F.D w)

namespace Supplies
variable (S : Supplies C) {w v u : C.G.W}

abbrev Args (w : C.G.W) := Vec ℕ (S.R.D w) (S.F.D w)
def act (f : C.G.Hom w v) (a : S.Args w) : S.Args v :=
  a.map id (S.R.map f) (S.F.map f)

@[simp] theorem act_id (a : S.Args w) : S.act (C.G.unit w) a = a := by
  have e (A : Fibre C.G) : A.map (C.G.unit w) = id := funext fun _ => A.one _
  simp [act,Vec.map,e]

@[simp] theorem act_comp (f : C.G.Hom w v) (g : C.G.Hom v u) (a : S.Args w) :
    S.act (C.G.comp f g) a = S.act g (S.act f a) := by
  have e (A : Fibre C.G) : A.map (C.G.comp f g) = A.map g ∘ A.map f := funext fun _ => A.two _ _ _
  simp [act,Vec.map,e,Function.comp_assoc]

@[simp] theorem act_n (f : C.G.Hom w v) (a : S.Args w) (i) :
    (S.act f a).n i = a.n i := rfl
@[simp] theorem act_r (f : C.G.Hom w v) (a : S.Args w) (i) :
    (S.act f a).r i = S.R.map f (a.r i) := rfl
@[simp] theorem act_c (f : C.G.Hom w v) (a : S.Args w) (i) :
    (S.act f a).c i = S.F.map f (a.c i) := rfl

inductive Fact (w : C.G.W)
  | member (n : ℕ) (X : S.R.D w)
  | element (X : S.R.D w) (F : S.F.D w)
  | gate (p : Gate) (t : S.M.D w) (a : S.Args w)
  | command (k : ℕ) (p : Body) (a : S.Args w)

inductive Request (w : C.G.W)
  | nums (k : ℕ) (p : Body) (X : S.R.D w) (a : S.Args w)
  | sets (k : ℕ) (p : Body) (F : S.F.D w) (a : S.Args w)
  | gate (p : Gate) (t : S.M.D w) (a : S.Args w)
  | command (k : ℕ) (p : Body) (a : S.Args w)

variable {S}
def Request.public : S.Request w → S.Fact w
  | .nums _ _ X a => .member (a.n 0) X
  | .sets _ _ F a => .element (a.r 0) F
  | .gate p t a => .gate p t a
  | .command k p a => .command k p a

def Request.map (f : C.G.Hom w v) : S.Request w → S.Request v
  | .nums k p X a => .nums k p (S.R.map f X) (S.act f a)
  | .sets k p F a => .sets k p (S.F.map f F) (S.act f a)
  | .gate p t a => .gate p (S.M.map f t) (S.act f a)
  | .command k p a => .command k p (S.act f a)

def Fact.map (f : C.G.Hom w v) : S.Fact w → S.Fact v
  | .member n X => .member n (S.R.map f X)
  | .element X F => .element (S.R.map f X) (S.F.map f F)
  | .gate p t a => .gate p (S.M.map f t) (S.act f a)
  | .command k p a => .command k p (S.act f a)

@[simp] theorem Request.public_map (q : S.Request w) (f : C.G.Hom w v) :
    (q.map f).public = q.public.map f := by cases q <;> rfl

@[simp] theorem Request.map_id (q : S.Request w) :
    q.map (C.G.unit w) = q := by cases q <;> simp [map]

@[simp] theorem Request.map_comp (q : S.Request w) (f : C.G.Hom w v) (g : C.G.Hom v u) :
    q.map (C.G.comp f g) = (q.map f).map g := by cases q <;> simp [map]

@[simp] theorem Fact.map_comp (q : S.Fact w) (f : C.G.Hom w v) (g : C.G.Hom v u) :
    q.map (C.G.comp f g) = (q.map f).map g := by cases q <;> simp [map]

end Supplies

structure Rights (S : Supplies C) where
  ok (d : ℕ) ⦃w⦄ : S.M.D w → S.Args w → Prop
  nums (k : ℕ) (p : Body) ⦃w⦄ : S.R.D w → S.Args w → Prop
  sets (k : ℕ) (p : Body) ⦃w⦄ : S.F.D w → S.Args w → Prop

namespace Rights
open OneY.PairPTO.ACA
variable {S : Supplies C} (R : Rights S) {w : C.G.W}

def allowed (m : ℕ) : S.Request w → Prop
  | .nums k p X a => p.depth ≤ m ∧ R.nums k p X a
  | .sets k p F a => p.depth ≤ m ∧ R.sets k p F a
  | .gate p t a => 0 < p.depth ∧ R.ok p.depth t a
  | .command _ p _ => p.depth ≤ m

def atom (P : S.Fact w → Prop) (p : Gate) (t : S.M.D w) (a : S.Args w) : Prop :=
  match p with
  | .eq i j => a.n i = a.n j
  | .rel k i j => standard k (a.n i) (a.n j)
  | .mem i j => P (.member (a.n i) (a.r j))
  | .elem i j => P (.element (a.r i) (a.c j))
  | _ => P (.gate p t a)

def inputs (P : S.Fact w → Prop) (p : Gate) (t : S.M.D w) (a : S.Args w) :=
  match p with
  | .nand p q => atom (S:=S) P p t a ∧ atom (S:=S) P q t a
  | .bar .num p => ∃ z : ℕ, atom (S:=S) P p t (a.number z)
  | .bar .real p => ∃ z : S.R.D w, atom (S:=S) P p t (a.real z)
  | _ => False

def positive (P : S.Fact w → Prop) (p : Body) (a : S.Args w) :=
  match p with
  | .base q => ∃ t, R.ok (Gate.matrix q).depth t a ∧ atom P (Gate.matrix q) t a
  | .pi k q => P (.command k q a)

def trial (P : S.Fact w → Prop) (k : ℕ) (p : Body) (a : S.Args w) :=
  ∃ z : ℕ → S.F.D w, R.positive P p (a.over k z)

def attack (P : S.Fact w → Prop) : S.Request w → Prop
  | .nums k p _ a | .sets k p _ a | .command k p a => R.trial P k p a
  | .gate p t a => inputs P p t a

end Rights
end GapStudy.Refutation
