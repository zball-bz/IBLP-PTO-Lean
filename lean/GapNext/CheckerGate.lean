import GapNext.WitnessObstruction

/-! Numerical addresses for one finite system of local tests. Each gate asks for finitely many truth bits, but the row number and the request are variable. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {B P Q : N → Prop} {e r b m n : N} {i j k l : ℕ}


inductive Addr : Type where
  | key
  | row
  | const (i : ℕ)
  | succ (x : Addr)
  | pair (x y : Addr)
  | left (x : Addr)
  | right (x : Addr)

namespace Addr

noncomputable def value (R : Raw W) (e r : N) : Addr → N
  | .key => e
  | .row => r
  | .const i => Numeric.num R i
  | .succ t => R.S (value R e r t)
  | .pair t u => R.pair (value R e r t) (value R e r u)
  | .left t => R.left (value R e r t)
  | .right t => R.right (value R e r t)

theorem term (a : Addr) (i j : ℕ) :
    Numeric.Term (fun R σ => value R (σ i) (σ j) a) := by
  induction a with
  | key => exact Numeric.Term.var i
  | row => exact Numeric.Term.var j
  | const n => exact Numeric.Term.number n
  | succ _ ih => exact ih.succ
  | pair _ _ h k => exact h.pair k
  | left _ h => exact h.left
  | right _ h => exact h.right

theorem pr {X : Type} [Primcodable X] {f g : X → ℕ}
    (a : Addr) (p : Primrec f) (q : Primrec g) :
    Primrec (fun x => value Raw.standardModel (f x) (g x) a) := by
  induction a with
  | key => exact p
  | row => exact q
  | const n => exact Primrec.const _
  | succ _ ih => exact Primrec.succ.comp ih
  | pair _ _ h k => exact Primrec₂.natPair.comp h k
  | left _ h => exact Primrec.fst.comp (Primrec.unpair.comp h)
  | right _ h => exact Primrec.snd.comp (Primrec.unpair.comp h)

end Addr

inductive Gate : Type where
  | atom (x : Addr)
  | neg (g : Gate)
  | and (g h : Gate)
  | ok

namespace Gate
def imp (a b : Gate) := (a.and b.neg).neg
def iff (a b : Gate) := (a.imp b).and (b.imp a)
def all (f : List Gate) := f.foldr Gate.and Gate.ok

noncomputable def eval (R : Raw W) (e r : N) (P : N → Prop) : Gate → Prop
  | .atom t => P (t.value R e r)
  | .neg p => ¬eval R e r P p
  | .and p q => eval R e r P p ∧ eval R e r P q
  | .ok => True

theorem eval_imp (p q : Gate) :
    (p.imp q).eval R e r P ↔ (p.eval R e r P → q.eval R e r P) := by
  simp [imp,eval]

theorem eval_iff (p q : Gate) :
    (p.iff q).eval R e r P ↔ (p.eval R e r P ↔ q.eval R e r P) := by
  rw [iff,eval,eval_imp,eval_imp]
  exact iff_iff_implies_and_implies.symm

theorem eval_all (l : List Gate) :
    (all l).eval R e r P ↔ ∀ p ∈ l, p.eval R e r P := by
  induction l with
  | nil => simp [all,eval]
  | cons h t ih =>
    rw [all,List.foldr_cons,eval]
    exact (and_congr Iff.rfl ih).trans (List.forall_mem_cons).symm

noncomputable def fits (R : Raw W) (e r m : N) : Gate → Prop
  | .atom t => W lessIndex (t.value R e r) m
  | .neg p => fits R e r m p
  | .and p q => fits R e r m p ∧ fits R e r m q
  | .ok => True

theorem agree {g : Gate} (f : g.fits R e r m) (p : ∀ i, W lessIndex i m → (P i↔Q i)) :
    g.eval R e r P ↔ g.eval R e r Q := by
  induction g with
  | atom t => exact p _ f
  | neg _ ih => exact not_congr (ih f)
  | and _ _ h k => exact and_congr (h f.1) (k f.2)
  | ok => rfl

theorem bound (g : Gate) (e r : ℕ) : ∃ m, ∀ k, m≤k → g.fits Raw.standardModel e r k := by
  induction g with
  | atom t =>
    exact ⟨t.value Raw.standardModel e r+1,fun k p => by rw [fits,standard_less];exact p⟩
  | neg _ ih => exact ih
  | ok => exact ⟨0,fun _ _ => trivial⟩
  | and _ _ h k =>
    obtain ⟨v,q⟩ := h
    obtain ⟨w,p⟩ := k
    exact ⟨max v w,fun _ l => ⟨q _ ((le_max_left ..).trans l),p _ ((le_max_right ..).trans l)⟩⟩

#print axioms agree
end Gate
end GapStudy.GapNext.Ceiling.Checker
