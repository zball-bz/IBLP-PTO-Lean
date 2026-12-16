import ZThree.Lex

/-!
Three-parameter first-order operations on a preceding stage. The
argument indices 0, 1 and 2 stand for the element to test and two
parameters. A finite program lists the allowed operations.
-/
namespace GapStudy.ThreeSort.Local
open Function
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {S : View M}
    {X Y Z : Type} {Γ : Ctx M X} {Δ : Ctx M Y} {π : Y → X}
    {V : X → View M} {n : X → M.N} {a b z : X → M.R}

inductive Clause where
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | earlier (i j : ℕ)
  | and (p q : Clause)
  | neg (p : Clause)
  | ex (i : ℕ) (p : Clause)
  deriving DecidableEq, Repr

namespace Clause
def eval (S : View M) (σ : ℕ → M.R) : Clause → Prop
  | .eq i j => σ i = σ j
  | .mem i j => S.mem (σ i) (σ j)
  | .earlier i j => S.lt (σ i) (σ j)
  | .and p q => p.eval S σ ∧ q.eval S σ
  | .neg p => ¬ p.eval S σ
  | .ex i p => ∃ a, S.has a ∧ p.eval S (update σ i a)

def imp (p q : Clause) := neg (and p (neg q))
def or (p q : Clause) := neg (and (neg p) (neg q))
def iff (p q : Clause) := and (imp p q) (imp q p)
def all (i : ℕ) (p : Clause) := neg (ex i (neg p))

@[simp] theorem eval_imp (S : View M) (σ : ℕ → M.R) (p q : Clause) :
    (imp p q).eval S σ ↔ (p.eval S σ → q.eval S σ) := by simp [imp,eval]
@[simp] theorem eval_or (S : View M) (σ : ℕ → M.R) (p q : Clause) :
    (or p q).eval S σ ↔ (p.eval S σ ∨ q.eval S σ) := by simp [or,eval];tauto
@[simp] theorem eval_iff (S : View M) (σ : ℕ → M.R) (p q : Clause) :
    (iff p q).eval S σ ↔ (p.eval S σ ↔ q.eval S σ) := by
  rw [iff,eval,eval_imp,eval_imp]
  exact iff_iff_implies_and_implies.symm
@[simp] theorem eval_all (S : View M) (σ : ℕ → M.R) (i : ℕ) (p : Clause) :
    (all i p).eval S σ ↔ ∀ a, S.has a → p.eval S (update σ i a) := by simp [all,eval]

theorem visible (p : Clause) (v : View.Visible Γ V)
    {σ : X → ℕ → M.R} (a : ∀ i, Term Γ.real (fun w => σ w i)) :
    Simple Γ (fun w => p.eval (V w) (σ w)) := by
  induction p generalizing X with
  | eq _ _ => exact Simple.eqR (a _) (a _)
  | mem _ _ => exact v.mem.eval (a _) (a _)
  | earlier _ _ => exact v.lt.eval (a _) (a _)
  | and _ _ ih jh => exact (ih v a).and (jh v a)
  | neg _ ih => exact (ih v a).neg
  | ex i _ ih =>
    refine exR ?_
    intro Y Δ π m x t
    refine (v.has.test m t).and
      (ih (σ:=fun w => update (σ (π w)) i (x w)) (v.comp m) ?_)
    intro j
    by_cases h : j=i
    · simp only [h,update_self];exact t
    simp only [update_of_ne h]
    exact m.real (a j)

def args (z a b : M.R) (i : ℕ) := if i = 0 then z else if i = 1 then a else b

def query (p : Clause) (S : View M) (a b z : M.R) := p.eval S (args z a b)

theorem query_def (p : Clause) (v : View.Visible Γ V)
    (h : Term Γ.real a) (l : Term Γ.real b) (k : Term Γ.real z) :
    Simple Γ (fun w => query p (V w) (a w) (b w) (z w)) := by
  refine visible p v (σ:=fun w => args (z w) (a w) (b w)) ?_
  intro i
  unfold args
  split_ifs <;> assumption

end Clause

namespace Program

def fire (B : Alphabet M) : List Clause → M.N → View M → M.R → M.R → M.R → Prop
  | [], _, _, _, _, _ => False
  | p::s, i, S, a, b, z => (i=B.zero ∧ p.query S a b z) ∨
      ∃ j, B.succ j=i ∧ fire B s j S a b z

theorem fire_def (B : Alphabet M) (p : List Clause) (v : View.Visible Γ V)
    (i : Term Γ.num n) (h : Term Γ.real a) (l : Term Γ.real b) (k : Term Γ.real z) :
    Simple Γ (fun w => fire B p (n w) (V w) (a w) (b w) (z w)) := by
  induction p generalizing X with
  | nil => exact Simple.bot _
  | cons p s ih =>
    simp only [fire]
    refine ((Simple.eq i (Term.const _)).and (p.query_def v h l k)).or (exN ?_)
    intro Y Δ π m j t
    exact (B.succ_def t (m.num i)).and (ih (v.comp m) t (m.real h) (m.real l) (m.real k))

theorem listed (B : Alphabet M) {p : Clause} {s : List Clause} (h : p ∈ s) :
    ∃ i, ∀ (S : View M) a b z, fire B s i S a b z ↔ p.query S a b z := by
  induction s with
  | nil => cases h
  | cons q s ih =>
    rcases List.mem_cons.mp h with rfl|k
    · exact ⟨B.zero,fun _ _ _ _ => by simp [fire,B.ar.succ_ne,Ground.succ,Ground.zero]⟩
    obtain ⟨i,t⟩ := ih k
    refine ⟨B.succ i,fun V a b z => ?_⟩
    rw [fire,← t]
    refine ⟨?_,fun e => .inr ⟨i,rfl,e⟩⟩
    rintro (⟨e,_⟩|⟨j,e,v⟩)
    · exact (B.ar.succ_ne i e).elim
    obtain rfl := B.ar.succ_inj e
    exact v

end Program
#print axioms Clause.visible
#print axioms Program.listed
end GapStudy.ThreeSort.Local
