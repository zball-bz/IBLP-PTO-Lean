import YNext.Turns
import YNext.FastWords

attribute [local csimp] YNext.Fast.root_eq YNext.Fast.child_eq

/-! The rank inequalities used to choose a branch are decided by
lexicographic comparisons of finite words. No ordinal evaluation occurs. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}


def seqTest : (a b : List ℕ) → Decidable (ZeroY.SeqLt a b)
  | _, [] => .isFalse (by intro h;cases h)
  | [], b::bs => .isTrue (.nil b bs)
  | a::as, b::bs =>
    if h : a < b then .isTrue (.head h)
    else if e : a=b then
      match seqTest as bs with
      | .isTrue t => .isTrue (by rw [e];exact .tail _ t)
      | .isFalse f => .isFalse (by
          intro t
          cases t with
          | head h' => exact h h'
          | tail _ t => exact f t)
    else .isFalse (by
      intro t
      cases t with
      | head h' => exact h h'
      | tail _ _ => exact e rfl)

theorem lex_lt {s t : GeneratedExpr} : rho s<rho t ↔ GeneratedLt s t :=
  Ordinal.typein_lt_typein _

theorem lex_le {s t : GeneratedExpr} : rho s≤rho t ↔ ¬GeneratedLt t s :=
  (not_lt (a:=rho t) (b:=rho s)).symm.trans (not_congr lex_lt)

def leTest (s t : GeneratedExpr) : Decidable (rho s≤rho t) :=
  match seqTest t.val.values s.val.values with
  | .isTrue h => .isFalse (fun q => (lex_le.mp q) h)
  | .isFalse h => .isTrue (lex_le.mpr h)

variable {f : ℕ→GeneratedExpr}

structure Index (s : GeneratedExpr) (f : ℕ→GeneratedExpr) where
  n : ℕ
  bound : rho s ≤ rho (f n)
  early : ∀ m, m<n → rho (f m)<rho s

namespace Index
def first (s : GeneratedExpr) (f : ℕ→GeneratedExpr) (h : ∃ n, rho s ≤ rho (f n)) :
    Index s f := by
  letI : DecidablePred (fun n => rho s≤rho (f n)) := fun _ => leTest _ _
  exact ⟨Nat.find h,Nat.find_spec h,fun _ l => lt_of_not_ge (Nat.find_min h l)⟩

theorem mono (x : Index s f) (y : Index t f) (le : rho s≤rho t) : x.n≤y.n :=
  le_of_not_gt (fun h => (x.early _ h).not_ge (le.trans y.bound))

theorem unique (x y : Index s f) : x.n=y.n := le_antisymm (x.mono y le_rfl) (y.mono x le_rfl)

theorem before (x : Index s f) (a : rho s ≤ rho (f n)) : x.n ≤ n :=
  le_of_not_gt (fun h => (x.early _ h).not_ge a)
end Index

def branch (s t : GeneratedExpr) (h : rho t<rho s) : Index t (child s) :=
  Index.first _ _ (YCompare.source_step h).2

theorem shorter (p : 0<size (child s n)) : 1<size s := by
  by_contra! h
  have q : (Numeric.ofSequence s.val.values).forest.parent (size s-1)=none := by
    cases e : (Numeric.ofSequence s.val.values).forest.parent (size s-1) with
    | none => rfl
    | some b => have := (Numeric.ofSequence s.val.values).forest.parent_left e;omega
  change 0<(Numeric.expandValues s.val.values s.val.legal n).length at p
  rw [Numeric.expandValues_of_no_parent _ _ _ q,List.length_take] at p
  unfold size at h;omega

#print axioms branch
end YNext.Book
