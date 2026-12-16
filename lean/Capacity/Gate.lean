import Refutation.Block

/-! A circuit on lower variables. A conjunction is compiled with
two levels of NAND. A universal binder is a prohibition. -/
namespace GapStudy.Refutation
open ThreeSort

inductive Gate where
  | eq (i j : ℕ)
  | rel (k i j : ℕ)
  | mem (i j : ℕ)
  | elem (i j : ℕ)
  | nand (left right : Gate)
  | bar (k : Kind) (p : Gate)
  deriving DecidableEq, Repr

namespace Gate

def depth : Gate → ℕ
  | .nand p q => max p.depth q.depth + 1
  | .bar _ p => p.depth + 1
  | _ => 0

def neg (p : Gate) : Gate := .nand p p

def compile : Low → Gate
  | .eq i j => .eq i j
  | .rel k i j => .rel k i j
  | .mem i j => .mem i j
  | .elem i j => .elem i j
  | .neg p => (compile p).neg
  | .and p q => neg (.nand (compile p) (compile q))
  | .all k p => .bar k (compile p).neg

def form : Gate → Low
  | .eq i j => .eq i j
  | .rel k i j => .rel k i j
  | .mem i j => .mem i j
  | .elem i j => .elem i j
  | .nand p q => .neg (.and p.form q.form)
  | .bar k p => .all k (.neg p.form)

variable {S : Site} (M : Worlds S) {w : S.W}

theorem neg_form (p : Gate) (a : M.Args w) :
    M.low M.raw a p.neg.form ↔ M.low M.raw a (.neg p.form) := by
  simp only [neg,form,Worlds.low,and_self]

theorem low_dneg (p : Low) (a : M.Args w) :
    M.low M.raw a (.neg (.neg p)) ↔ M.low M.raw a p :=
  ⟨fun h => M.low_contra fun _ f e => h f e,fun h _ f u => M.low_refute u (M.low_keep f h)⟩

theorem correct (p : Low) (a : M.Args w) :
    M.low M.raw a (compile p).form ↔ M.low M.raw a p := by
  induction p generalizing w a with
  | eq | rel | mem | elem => exact Iff.rfl
  | neg p ih =>
    rw [compile,neg_form,Worlds.low,Worlds.low]
    exact forall_congr' fun _ => forall_congr' fun _ => not_congr (ih _)
  | and p q ih jh =>
    rw [compile,neg_form,form,low_dneg]
    exact and_congr (ih _) (jh _)
  | all k p ih =>
    have t {v} (b : M.Args v) : M.low M.raw b (.neg (compile p).neg.form) ↔ M.low M.raw b p :=
      Iff.trans (b:=M.low M.raw b (.neg (.neg (compile p).form)))
        (forall_congr' fun _ => forall_congr' fun _ => not_congr (neg_form _ _ _))
        ((low_dneg _ _ _).trans (ih b))
    cases k <;> simp only [compile,form,Worlds.low] <;>
      exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => t _

def matrix (p : Low) := compile (eliminate p)

theorem matrix_iff (p : Low) (a : M.Args w) :
    M.low M.raw a (matrix p).form ↔ M.low M.upper a p :=
  (correct M _ _).trans (M.eliminate_iff p a)

#print axioms matrix_iff
end Gate
end GapStudy.Refutation
