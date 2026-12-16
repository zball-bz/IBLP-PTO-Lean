import ZThree.FiniteObjects

/-!
First-order patterns with abstract variable slots. Binding adds a
fresh coordinate. Compilation to the actual forcing query assigns
one fresh numerical index at a time and preserves forcing under
the corresponding assignment.
-/
namespace GapStudy.ThreeSort.Local.Obj.Engine
open Function Space
variable {M : Model} {D : Basis M} {X Y : Type}

inductive Pattern : Type → Type 1
  | eq {X : Type} (i j : X) : Pattern X
  | mem {X : Type} (i j : X) : Pattern X
  | order {X : Type} (i j : X) : Pattern X
  | rel {X : Type} (n : ℕ) (i j : X) : Pattern X
  | neg {X : Type} (p : Pattern X) : Pattern X
  | and {X : Type} (p q : Pattern X) : Pattern X
  | ex {X : Type} (p : Pattern (Option X)) : Pattern X

namespace Pattern
open Arith (adjoin)

def eval (P a : Obj D) (L : Symbols D) : {X : Type} →
    (X → Obj D) → Obj D → Pattern X → Prop
  | _, σ, _, .eq i j => σ i=σ j
  | _, σ, _, .mem i j => Obj.mem (σ i) (σ j)
  | _, σ, _, .order i j => before (σ i) (σ j)
  | _, σ, p, .rel n i j => L n (σ i) (σ j) p
  | _, σ, p, .neg q => Deny P (fun r => eval P a L σ r q) p
  | _, σ, p, .and q r => eval P a L σ p q ∧ eval P a L σ p r
  | _, σ, p, .ex q =>
    Positive P (fun r => ∃ y, Obj.mem y a ∧ eval P a L (adjoin σ y) r q) p

def rename : {X Y : Type} → (X → Y) → Pattern X → Pattern Y
  | _, _, f, .eq i j => .eq (f i) (f j)
  | _, _, f, .mem i j => .mem (f i) (f j)
  | _, _, f, .order i j => .order (f i) (f j)
  | _, _, f, .rel n i j => .rel n (f i) (f j)
  | _, _, f, .neg p => .neg (rename f p)
  | _, _, f, .and p q => .and (rename f p) (rename f q)
  | _, _, f, .ex p => .ex (rename (Option.map f) p)

theorem rename_eval (P a : Obj D) (L : Symbols D) (φ : Pattern X)
    (f : X → Y) (σ : Y → Obj D) (p : Obj D) :
    (φ.rename f).eval P a L σ p ↔ φ.eval P a L (σ ∘ f) p := by
  induction φ generalizing Y p with
  | eq | mem | order | rel => rfl
  | and _ _ ih jh => exact and_congr (ih _ _ _) (jh _ _ _)
  | neg _ ih =>
    rw [rename,eval,eval]
    exact iff_of_eq (congrArg (fun h => Deny P h p) (funext fun q => propext (ih _ _ q)))
  | ex _ ih =>
    rw [rename,eval,eval]
    refine iff_of_eq (congrArg (fun h => Positive P h p) (funext fun q => propext ?_))
    refine exists_congr fun x => and_congr Iff.rfl ((ih _ _ _).trans ?_)
    have e : adjoin σ x ∘ Option.map f=adjoin (σ ∘ f) x := by
      funext i
      cases i <;> rfl
    rw [e]

def compile : {X : Type} → (X → ℕ) → ℕ → Pattern X → Query
  | _, f, _, .eq i j => .eq (f i) (f j)
  | _, f, _, .mem i j => .mem (f i) (f j)
  | _, f, _, .order i j => .order (f i) (f j)
  | _, f, _, .rel n i j => .relation n (f i) (f j)
  | _, f, n, .neg p => .neg (compile f n p)
  | _, f, n, .and p q => .and (compile f n p) (compile f n q)
  | _, f, n, .ex p => .ex n (compile (adjoin f n) (n+1) p)

theorem compile_eval (P a : Obj D) (L : Symbols D) (φ : Pattern X)
    (f : X → ℕ) (n : ℕ) (h : ∀ x, f x<n) (σ : ℕ → Obj D) (p : Obj D) :
    (φ.compile f n).Force P a L σ p ↔ φ.eval P a L (σ ∘ f) p := by
  induction φ generalizing n σ p with
  | eq | mem | order | rel => rfl
  | and _ _ ih jh => exact and_congr (ih _ _ h _ _) (jh _ _ h _ _)
  | neg _ ih =>
    rw [compile,Query.Force,eval]
    exact iff_of_eq (congrArg (fun h => Deny P h p) (funext fun q => propext (ih _ _ h _ q)))
  | ex _ ih =>
    have t : ∀ i, adjoin f n i<n+1 := by
      rintro (_|i)
      · exact Nat.lt_succ_self _
      exact Nat.lt_succ_of_lt (h _)
    rw [compile,Query.Force,eval]
    refine iff_of_eq (congrArg (fun h => Positive P h p) (funext fun q => propext ?_))
    refine exists_congr fun y => and_congr Iff.rfl ((ih _ _ t _ _).trans ?_)
    have e : update σ n y ∘ adjoin f n=adjoin (σ ∘ f) y := by
      funext i
      cases i with
      | none => exact update_self _ _ _
      | some i => exact update_of_ne (h i).ne _ _
    rw [e]

end Pattern
#print axioms Pattern.compile_eval
end GapStudy.ThreeSort.Local.Obj.Engine
