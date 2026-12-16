import YNext.Transfer
import YNext.Engrave

/-! Finite prices for a complete pair. Positions 0 and 2 are charged
by its two slots. Position 1 is the admissible bound for the prefix
before attaching slot 1, position 3 for the pair. Full positions use
four fixed roots of the next band. These never collide with the free
roots of that band. -/
namespace YNext.Rates
open YNext.Priced
open OneY.PairPTO
open Classical
noncomputable section
variable {r k i j l n m : ℕ}
variable {x y z : Name r 4} {C D E M N : Cluster r 4}
variable {p q : Fee r 4} {S T : Finset (Name r 4)} {f : Name r 4→Name r 4}


instance name_countable : Countable (Name r 4) :=
  Function.Injective.countable (f:=fun x : Name r 4 => x.raw.name)
    (fun _ _ e => Name.ext (Window.Point.ext e))

instance cluster_countable : Countable (Cluster r 4) :=
  Function.Injective.countable (f:=fun u : Cluster r 4 => u.pos)
    (by intro x y e;cases x;cases y;congr)

structure Strip (r : ℕ) where
  lead : Name r 4
  body : Cluster r 4
  free : lead.free
  split : lead<body.low

instance strip_countable : Countable (Strip r) :=
  Function.Injective.countable (f:=fun u : Strip r => (u.lead,u.body))
    (by intro x y e;cases x;cases y;obtain ⟨_,_⟩ := Prod.mk.inj e;congr)

namespace Strip
variable {A B F : Strip r}

def mark (A : Strip r) (i : Fin 4) := if i=0 then A.lead else A.body.pos (i-1)
def high (A : Strip r) := A.body.high
def Before (A B : Strip r) := A.high<B.lead

theorem span (A : Strip r) : A.lead<A.high := A.split.trans A.body.span

theorem Before.trans (a : A.Before B) (b : B.Before F) : A.Before F :=
  lt_trans a (B.span.trans b)

theorem rank (A : Strip r) : StrictMono A.mark := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals first | exact A.split.trans_le (A.body.first _) | exact A.body.strict (by decide)

theorem bottom (A : Strip r) (i : Fin 4) : A.lead≤A.mark i :=
  A.rank.monotone (Fin.zero_le _)

theorem cap (A : Strip r) (i : Fin 4) : A.mark i<A.high := by
  have u : A.mark 3<A.high := A.body.strict (by decide : (2:Fin 4)<3)
  exact (A.rank.monotone (Fin.le_last _)).trans_lt u

theorem mobile (A : Strip r) (i : Fin 4) : (A.mark i).free := Name.above (A.bottom i) A.free

end Strip

abbrev Role (r : ℕ) := Option (Strip r)
namespace Role
variable {A B F : Role r}

def Before : Role r → Role r → Prop
  | some a, some b => a.Before b
  | some _, none => True
  | none, _ => False

theorem Before.trans (a : Before A B) (b : Before B F) : Before A F := by
  cases A <;> cases B <;> cases F <;> first | exact Strip.Before.trans a b | contradiction | trivial

def fee (k : ℕ) (A : Role r) (i : Fin 4) : Fee r 4 :=
  match A with
  | none => ⟨k+1,Name.pin r i⟩
  | some a => ⟨k,a.mark i⟩

theorem within (k : ℕ) (A : Role r) {i j : Fin 4} (l : i<j) :
    (fee k A i).Before (fee k A j) := by
  cases A with
  | none => exact .inr ⟨rfl,Name.pin_lt l⟩
  | some a => exact .inr ⟨rfl,a.rank l⟩

theorem later_band (l : k<n) (A B : Role r) (i j : Fin 4) :
    (fee k A i).Before (fee n B j) := by
  cases A <;> cases B <;> simp only [fee,Fee.Before]
  · exact .inl (by omega)
  · rename_i b
    rcases (show k+1≤n from l).eq_or_lt with e|e
    · exact .inr ⟨e,Name.focus (b.mobile _) _⟩
    exact .inl e
  · exact .inl (by omega)
  exact .inl l

theorem same_band (l : Before A B) (k : ℕ) (i j : Fin 4) :
    (fee k A i).Before (fee k B j) := by
  cases A with
  | none => contradiction
  | some a =>
    cases B with
    | none => exact .inl (Nat.lt_succ_self _)
    | some b => exact .inr ⟨rfl,((a.cap i).trans l).trans_le (b.bottom _)⟩

end Role
#print axioms Role.later_band
#print axioms Role.same_band
end
end YNext.Rates
