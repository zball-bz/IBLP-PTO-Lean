import GapNext.CheckerSchema

/-! Finite assignment tuples, separate locations for equality, atomic relations and truth, and reserved names for numerals and existential witnesses. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {B P Q : N → Prop} {e r b m n : N} {i j k l : ℕ}


noncomputable section

def tuple (R : Raw W) (k : ℕ) (σ : ℕ → N) : N :=
  Nat.rec (motive:=fun _ => (ℕ → N) → N) (fun _ => R.zero)
    (fun _ b s => R.pair (s 0) (b (s ∘ Nat.succ))) k σ

def coord (R : Raw W) (z : N) (i : ℕ) : N :=
  Nat.rec (motive:=fun _ => N → N) R.left (fun _ f x => f (R.right x)) i z

theorem tuple_step (R : Raw W) (k : ℕ) (σ : ℕ → N) :
    tuple R (k+1) σ=R.pair (σ 0) (tuple R k (σ ∘ Nat.succ)) := rfl

theorem coord_step (R : Raw W) (z : N) (i : ℕ) :
    coord R z (i+1)=coord R (R.right z) i := rfl

theorem coord_tuple (R : Raw W) (σ : ℕ → N) (h : i<k) : coord R (tuple R k σ) i=σ i := by
  induction k generalizing i σ with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => exact R.left_pair _ _
    | succ i =>
      rw [tuple_step,coord_step,R.right_pair]
      exact ih _ (Nat.lt_of_succ_lt_succ h)

theorem tuple_eq {σ τ : ℕ → N} (R : Raw W) (h : ∀ i<k, σ i=τ i) :
    tuple R k σ=tuple R k τ := by
  induction k generalizing σ τ with
  | zero => rfl
  | succ k ih =>
    rw [tuple_step,tuple_step,h 0 (Nat.succ_pos _)]
    exact congrArg _ (ih fun i p => h (i+1) (Nat.succ_lt_succ p))

def eqLoc (R : Raw W) (x y : N) := R.pair R.zero (R.pair x y)
def relLoc (R : Raw W) (i x y : N) := R.pair (R.S R.zero) (R.pair i (R.pair x y))
def numer (R : Raw W) (n : N) := R.S (R.pair R.zero n)
def values (R : Raw W) (r : N) (i : ℕ) := coord R (R.left r) i

namespace Schema
variable (C : Schema) (R : Raw W)

def input (p : Formula) (σ : ℕ → N) :=
  R.pair (Numeric.num R (C.id p)) (tuple R C.arity σ)
def loc (p : Formula) (σ : ℕ → N) :=
  R.pair (R.S (R.S R.zero)) (C.input R p σ)
def fresh (p : Formula) (σ : ℕ → N) :=
  R.S (R.pair (R.S (Numeric.num R (C.id p))) (tuple R C.arity σ))

def Holds (B : N → Prop) (p : Formula) (σ : ℕ → N) := B (C.loc R p σ)

theorem holds_eq {σ τ : ℕ → N} (h : ∀ i<C.arity, σ i=τ i) (p : Formula) :
    C.Holds R B p σ ↔ C.Holds R B p τ := by
  rw [Holds,Holds,loc,loc,input,input,tuple_eq R h]

theorem fresh_eq {σ τ : ℕ → N} (h : ∀ i<C.arity, σ i=τ i) (p : Formula) :
    C.fresh R p σ=C.fresh R p τ := by rw [fresh,fresh,tuple_eq R h]

end Schema

namespace Addr

def tuple (k : ℕ) (σ : ℕ → Addr) : Addr :=
  Nat.rec (motive:=fun _ => (ℕ → Addr) → Addr) (fun _ => .const 0)
    (fun _ b s => .pair (s 0) (b (s ∘ Nat.succ))) k σ

def coord (z : Addr) (i : ℕ) : Addr :=
  Nat.rec (motive:=fun _ => Addr → Addr) Addr.left (fun _ f x => f x.right) i z

theorem tuple_value (k : ℕ) (σ : ℕ → Addr) :
    (tuple k σ).value R e r=Checker.tuple R k (fun i => (σ i).value R e r) := by
  induction k generalizing σ with
  | zero => rfl
  | succ k ih =>
    rw [tuple_step]
    exact congrArg _ (ih (σ ∘ Nat.succ))

theorem coord_value (z : Addr) (i : ℕ) :
    (coord z i).value R e r=Checker.coord R (z.value R e r) i := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih => exact ih z.right

end Addr

#print axioms coord_tuple
end
end GapStudy.GapNext.Ceiling.Checker
