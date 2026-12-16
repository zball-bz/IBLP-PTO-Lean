import ZThree.GoodSet

/-! A first-order arithmetic interface for transferring finite
geometric statements. The distinguished comparison structure is
ordinary arithmetic. No variable over sets or graphs occurs in
the transfer rule.
-/
namespace GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function

structure World where
  N : Type
  pred : ℕ → N → N → Prop
  raw : Raw pred
  truth : ∀ p, numberTruth p → ∀ ρ,
    p.Real pred (fun _ => True) ρ (fun _ _ => False)

noncomputable section

abbrev genuine : World where
  N := ℕ
  pred := OneY.PairPTO.ACA.standard
  raw := Raw.standardModel
  truth := fun p h ρ => (p.forget_real h.1 OneY.PairPTO.ACA.standard _ (fun _ => False) ρ _).mpr (h.2 ρ)

abbrev model {M : Model} (a : Raw M.pred) (t : History.TrueArithmetic M) : World where
  N := M.N
  pred := M.pred
  raw := a
  truth := by
    intro p h ρ
    obtain ⟨u⟩ := M.real
    have f := t p h ρ (fun _ => Arithmetic.setOfReal M u) (fun _ => ⟨u,rfl⟩)
    exact (p.forget_real h.1 _ _ (fun _ => False) _ _).mpr
      ((p.forget_real h.1 _ _ (fun _ => False) _ _).mp f)

end

inductive Expr : Type → Type 1
  | eq {X : Type} (i j : X) : Expr X
  | rel {X : Type} (n : ℕ) (i j : X) : Expr X
  | neg {X : Type} (p : Expr X) : Expr X
  | and {X : Type} (p q : Expr X) : Expr X
  | ex {X : Type} (p : Expr (Option X)) : Expr X

def adjoin {X Y : Type} (ρ : X → Y) (y : Y) : Option X → Y
  | none => y
  | some i => ρ i

namespace Expr
variable {X Y : Type}

def eval (A : World) : {X : Type} → (X → A.N) → Expr X → Prop
  | _, ρ, .eq i j => ρ i=ρ j
  | _, ρ, .rel n i j => A.pred n (ρ i) (ρ j)
  | _, ρ, .neg p => ¬eval A ρ p
  | _, ρ, .and p q => eval A ρ p ∧ eval A ρ q
  | _, ρ, .ex p => ∃ y, eval A (adjoin ρ y) p

def rename : {X Y : Type} → (X → Y) → Expr X → Expr Y
  | _, _, f, .eq i j => .eq (f i) (f j)
  | _, _, f, .rel n i j => .rel n (f i) (f j)
  | _, _, f, .neg p => .neg (rename f p)
  | _, _, f, .and p q => .and (rename f p) (rename f q)
  | _, _, f, .ex p => .ex (rename (Option.map f) p)

theorem rename_eval (p : Expr X) (A : World) (f : X → Y) (ρ : Y → A.N) :
    eval A ρ (rename f p) ↔ eval A (ρ ∘ f) p := by
  induction p generalizing Y with
  | eq | rel => rfl
  | neg _ ih => exact not_congr (ih f ρ)
  | and _ _ ih jh => exact and_congr (ih f ρ) (jh f ρ)
  | ex p ih =>
    rw [rename,eval,eval]
    refine exists_congr fun y => (ih _ _).trans ?_
    have e : adjoin ρ y ∘ Option.map f = adjoin (ρ ∘ f) y := by
      funext i
      cases i <;> rfl
    rw [e]

def translate : {X : Type} → (X → ℕ) → ℕ → Expr X → Formula
  | _, f, _, .eq i j => .eq (f i) (f j)
  | _, f, _, .rel n i j => .rel n (f i) (f j)
  | _, f, n, .neg p => .neg (translate f n p)
  | _, f, n, .and p q => .and (translate f n p) (translate f n q)
  | _, f, n, .ex p => .ex n (translate (adjoin f n) (n+1) p)

theorem first (p : Expr X) (f : X → ℕ) (n : ℕ) :
    (p.translate f n).firstOrder := by
  induction p generalizing n with
  | eq | rel => trivial
  | neg _ ih => exact ih _ _
  | and _ _ ih jh => exact ⟨ih _ _,jh _ _⟩
  | ex _ ih => exact ih _ _

theorem translate_eval (p : Expr X) (A : World) (f : X → ℕ) (n : ℕ)
    (h : ∀ x, f x<n) (ρ : ℕ → A.N) :
    (p.translate f n).Real A.pred (fun _ => True) ρ (fun _ _ => False) ↔ eval A (ρ ∘ f) p := by
  induction p generalizing n ρ with
  | eq | rel => rfl
  | neg _ ih => exact not_congr (ih _ _ h _)
  | and _ _ ih jh => exact and_congr (ih _ _ h _) (jh _ _ h _)
  | ex p ih =>
    have v : ∀ i, adjoin f n i<n+1 := by
      rintro (_|x)
      · exact Nat.lt_succ_self _
      exact Nat.lt_succ_of_lt (h _)
    rw [translate,Formula.Real,eval]
    refine exists_congr fun y => (ih _ _ v _).trans ?_
    have e : update ρ n y ∘ adjoin f n = adjoin (ρ ∘ f) y := by
      funext i
      cases i with
      | none => exact update_self _ _ _
      | some i => exact update_of_ne (h i).ne _ _
    rw [e]

theorem transfer (p : Expr Empty) (A : World) (h : eval genuine Empty.elim p) :
    eval A Empty.elim p := by
  let q := p.translate Empty.elim 0
  have t : numberTruth q := by
    refine ⟨p.first _ _,?_⟩
    intro ρ
    have w := p.translate_eval genuine Empty.elim 0 (fun x => nomatch x) ρ
    exact (q.forget_real (p.first _ _) _ _ (fun _ => False) ρ _).mp
      (w.mpr (by rwa [show ρ ∘ Empty.elim = (Empty.elim : Empty → genuine.N) from
        funext fun x => nomatch x]))
  have v := (p.translate_eval A Empty.elim 0 (fun x => nomatch x)
    (fun _ => A.raw.zero)).mp (A.truth q t _)
  rwa [show (fun _ => A.raw.zero) ∘ Empty.elim = (Empty.elim : Empty → A.N) from
    funext fun x => nomatch x] at v

end Expr
#print axioms Expr.transfer
end GapStudy.ThreeSort.Local.Arith
