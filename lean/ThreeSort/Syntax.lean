import Mathlib.Logic.Function.Basic
import Mathlib.Data.Nat.Basic

/-! A three-sorted relational language. Each sort has its own de Bruijn
indices. The numerical signature uses binary relations as in the upstream calculus.
The model does not identify its numbers with the metatheory's naturals. -/
namespace GapStudy.ThreeSort

inductive Kind where
  | num
  | real
  deriving DecidableEq, Repr

/-- The first two arguments of each extensionality law are internal
objects. Quantification is restricted to the sorts of this model. -/
structure Model where
  N : Type
  R : Type
  F : Type
  num : Nonempty N
  real : Nonempty R
  fam : Nonempty F
  pred : ℕ → N → N → Prop
  lower : N → R → Prop
  upper : R → F → Prop
  real_ext : ∀ {x y}, (∀ n, lower n x ↔ lower n y) → x = y
  fam_ext : ∀ {x y}, (∀ r, upper r x ↔ upper r y) → x = y

def Model.Val (M : Model) : Kind → Type
  | .num => M.N
  | .real => M.R

def Model.Out (M : Model) : Kind → Type
  | .num => M.R
  | .real => M.F

def Model.belongs (M : Model) : (k : Kind) → M.Val k → M.Out k → Prop
  | .num => M.lower
  | .real => M.upper

structure Env (M : Model) where
  n : ℕ → M.N
  r : ℕ → M.R
  f : ℕ → M.F

variable {M : Model}

def cons {A : Type} (v : ℕ → A) (a : A) : ℕ → A
  | 0 => a
  | i+1 => v i

namespace Env
def bind (ρ : Env M) : (k : Kind) → M.Val k → Env M
  | .num, x => {ρ with n := cons ρ.n x}
  | .real, x => {ρ with r := cons ρ.r x}

def top (ρ : Env M) (a : M.F) : Env M := {ρ with f := cons ρ.f a}
def pull (ρ : Env M) (u : ℕ → ℕ) : Env M := {ρ with f := ρ.f ∘ u}

theorem top_bind (ρ : Env M) (a : M.F) (k : Kind) (x : M.Val k) :
    (ρ.top a).bind k x = (ρ.bind k x).top a := by cases k <;> rfl

@[simp] theorem bind_f (ρ : Env M) (k : Kind) (x : M.Val k) :
    (ρ.bind k x).f = ρ.f := by cases k <;> rfl

theorem pull_bind (ρ : Env M) (u : ℕ → ℕ) (k : Kind) (x : M.Val k) :
    (ρ.pull u).bind k x = (ρ.bind k x).pull u := by cases k <;> rfl

def lift (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => u j+1

theorem pull_lift (ρ : Env M) (u : ℕ → ℕ) (a : M.F) :
    (ρ.top a).pull (lift u) = (ρ.pull u).top a := by
  have e : cons ρ.f a ∘ lift u = cons (ρ.f ∘ u) a := by
    funext i
    cases i <;> rfl
  simp [pull,top,e]

@[simp] theorem pull_succ (ρ : Env M) (a : M.F) : (ρ.top a).pull Nat.succ = ρ := rfl

end Env

/-- A low formula can have arbitrary free family parameters. -/
inductive Low where
  | eq (n m : ℕ)
  | rel (p i j : ℕ)
  | mem (n r : ℕ)
  | elem (r f : ℕ)
  | neg (p : Low)
  | and (p q : Low)
  | all (k : Kind) (p : Low)
  deriving DecidableEq, Repr

namespace Low
def eval (ρ : Env M) : Low → Prop
  | .eq i j => ρ.n i = ρ.n j
  | .rel i j k => M.pred i (ρ.n j) (ρ.n k)
  | .mem i j => M.lower (ρ.n i) (ρ.r j)
  | .elem i j => M.upper (ρ.r i) (ρ.f j)
  | .neg p => ¬p.eval ρ
  | .and p q => p.eval ρ ∧ q.eval ρ
  | .all k p => ∀ x, p.eval (ρ.bind k x)

def rename (u : ℕ → ℕ) : Low → Low
  | .eq i j => .eq i j
  | .rel i j k => .rel i j k
  | .mem i j => .mem i j
  | .elem i j => .elem i (u j)
  | .neg p => .neg (p.rename u)
  | .and p q => .and (p.rename u) (q.rename u)
  | .all k p => .all k (p.rename u)

theorem rename_eval (p : Low) (u : ℕ → ℕ) (ρ : Env M) :
    (p.rename u).eval ρ ↔ p.eval (ρ.pull u) := by
  induction p generalizing ρ with
  | neg _ ih => exact not_congr (ih ρ)
  | and _ _ ih jh => exact and_congr (ih _) (jh _)
  | all k _ ih =>
    rw [rename,eval,eval]
    exact forall_congr' fun x => by rw [ih,Env.pull_bind]
  | _ => rfl

def imp (p q : Low) : Low := .neg (.and p (.neg q))
def iff (p q : Low) : Low := .and (p.imp q) (q.imp p)

@[simp] theorem imp_eval (p q : Low) (ρ : Env M) :
    (p.imp q).eval ρ ↔ (p.eval ρ → q.eval ρ) := by
  simp [imp,eval,not_and]

@[simp] theorem iff_eval (p q : Low) (ρ : Env M) :
    (p.iff q).eval ρ ↔ (p.eval ρ ↔ q.eval ρ) := by
  rw [iff,eval,imp_eval,imp_eval]
  exact iff_iff_implies_and_implies.symm

def realEq (i j : ℕ) := all .num ((mem 0 i).iff (mem 0 j))
def famEq (i j : ℕ) := all .real ((elem 0 i).iff (elem 0 j))

@[simp] theorem realEq_eval (i j : ℕ) (ρ : Env M) :
    (realEq i j).eval ρ ↔ ρ.r i = ρ.r j := by
  simp only [realEq,eval,iff_eval,Env.bind,cons]
  exact ⟨M.real_ext,fun h n => by rw [h]⟩

@[simp] theorem famEq_eval (i j : ℕ) (ρ : Env M) :
    (famEq i j).eval ρ ↔ ρ.f i = ρ.f j := by
  simp only [famEq,eval,iff_eval,Env.bind,cons]
  exact ⟨M.fam_ext,fun h r => by rw [h]⟩
end Low

/-- Full formulas have unrestricted interleavings. Existentials and
the remaining propositional connectives are definable. -/
inductive Full where
  | low (p : Low)
  | neg (p : Full)
  | and (p q : Full)
  | all (k : Kind) (p : Full)
  | allF (p : Full)
  deriving DecidableEq, Repr

namespace Full
def eval (ρ : Env M) : Full → Prop
  | .low p => p.eval ρ
  | .neg p => ¬p.eval ρ
  | .and p q => p.eval ρ ∧ q.eval ρ
  | .all k p => ∀ x, p.eval (ρ.bind k x)
  | .allF p => ∀ a, p.eval (ρ.top a)

def ex (k : Kind) (p : Full) := neg (all k (neg p))
def exF (p : Full) := neg (allF (neg p))

theorem ex_eval (p : Full) (k : Kind) (ρ : Env M) :
    (ex k p).eval ρ ↔ ∃ x, p.eval (ρ.bind k x) := by simp [ex,eval]

theorem exF_eval (p : Full) (ρ : Env M) :
    (exF p).eval ρ ↔ ∃ a, p.eval (ρ.top a) := by simp [exF,eval]
end Full

/-- `true` stands for a universal family quantifier. -/
def quantify {X : Type} (univ : Bool) (p : X → Prop) : Prop :=
  if univ then ∀ x, p x else ∃ x, p x

inductive Front where
  | leaf (p : Low)
  | bind (univ : Bool) (p : Front)
  deriving DecidableEq, Repr

namespace Front
def eval (ρ : Env M) : Front → Prop
  | .leaf p => p.eval ρ
  | .bind b p => quantify b fun a => p.eval (ρ.top a)

def full : Front → Full
  | .leaf p => .low p
  | .bind true p => .allF p.full
  | .bind false p => p.full.exF

theorem full_eval (p : Front) (ρ : Env M) : p.full.eval ρ ↔ p.eval ρ := by
  induction p generalizing ρ with
  | leaf => rfl
  | bind b p ih =>
    cases b with
    | false => rw [full,Full.exF_eval];exact exists_congr fun _ => ih _
    | true => exact forall_congr' fun _ => ih _

def signs : Front → List Bool
  | .leaf _ => []
  | .bind b p => b :: p.signs

def rename (u : ℕ → ℕ) : Front → Front
  | .leaf p => .leaf (p.rename u)
  | .bind b p => .bind b (p.rename (Env.lift u))

theorem rename_eval (p : Front) (u : ℕ → ℕ) (ρ : Env M) :
    (p.rename u).eval ρ ↔ p.eval (ρ.pull u) := by
  induction p generalizing ρ u with
  | leaf p => exact p.rename_eval _ _
  | bind b p ih =>
    cases b <;> simp only [rename,eval,quantify,ih,Env.pull_lift]

@[simp] theorem rename_signs (p : Front) (u : ℕ → ℕ) : (p.rename u).signs = p.signs := by
  induction p generalizing u <;> simp [rename,signs, *]

end Front
end GapStudy.ThreeSort
