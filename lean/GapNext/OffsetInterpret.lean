import GapNext.OffsetAddress

/-! For each fixed first-order formula, evaluation on the transitive port is a bounded predicate in the ambient model, uniformly in all assignments presented by bounded graphs. -/
namespace GapStudy.GapNext.Offset
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling Iterate
variable {d₀ : ℕ} {S : Chain V d₀}

namespace Port
variable (C : Port V)


variable {f' g' : X → C.Obj}

theorem atom_term (a : Term Γ (fun x => (f' x).val)) (b : Term Γ (fun x => (g' x).val)) (i : ℕ) :
    Def V Γ (fun x => C.view i (f' x) (g' x)) := by
  rcases Nat.eq_zero_or_pos i with rfl|p
  · exact Def.mem a b
  simp only [view,Clean.rel,if_neg (Nat.ne_of_gt p)]
  by_cases q : i=1 ∨ i=3 ∨ i=5 ∨ i=7 ∨ i=9
  · simp only [if_pos q]
    rcases q with rfl|rfl|rfl|rfl|rfl
    · exact (Def.mem a (Term.const C.head.omega)).congr fun _ => (C.head.numbers _).symm
    · exact (Def.eq a (Term.const C.head.carrier)).congr fun _ => (C.head.nameA _).symm
    · exact (Def.eq a (Term.const C.head.height)).congr fun _ => (C.head.nameHeight _).symm
    · exact (Def.eq a (Term.const C.head.omega)).congr fun _ => (C.head.nameOmega _).symm
    exact (Def.mem a (Term.const C.head.carrier)).congr fun _ => (C.head.old _).symm
  simp only [if_neg q]
  exact (Def.eq a a).neg.congr fun _ => by simp

theorem atom (a : C.Elem Γ f') (b : C.Elem Γ g') (i : ℕ) :
    Def V Γ (fun x => C.view i (f' x) (g' x)) :=
  Eval.bind a C.support (Eval.bind (b.fst C.repr) C.support
    (C.atom_term (f':=fun z => z.1.2) (g':=Prod.snd)
      ((Term.snd Γ C.repr).fst C.repr) (Term.snd _ _) i))

theorem update {σ : X → ℕ → C.Obj} (a : ∀ i, C.Elem Γ (fun x => σ x i))
    (i : ℕ) (b : C.Elem Γ f') (j : ℕ) : C.Elem Γ (fun x => Function.update (σ x) i (f' x) j) := by
  by_cases h : j=i
  · subst j
    simp only [update_self]
    exact b
  simp only [update_of_ne h]
  exact a _

theorem evaluate (p : Formula) (t : p.firstOrder) {σ : X → ℕ → C.Obj}
    (h : ∀ i, C.Elem Γ (fun x => σ x i)) :
    Def V Γ (fun x => Test.At C.view p (σ x)) := by
  induction p generalizing X with
  | eq i j => exact C.equal (h i) (h j)
  | rel r i j => exact C.atom (h i) (h j) r
  | neg _ ih => exact (ih t h).neg
  | and _ _ ih jh => exact (ih t.1 h).and (jh t.2 h)
  | ex i p ih =>
    refine C.ex (P:=fun x y => Test.At C.view p (Function.update (σ x) i y)) ?_
    intro Y Δ π m y v
    exact ih t (C.update (σ:=σ ∘ π) (fun j => Eval.comp (h j) π m) i (C.object v))
  | mem | exSet => exact t.elim

theorem picks {σ : X → ℕ → C.Obj} (a : ∀ i, C.Elem Γ (fun x => σ x i))
    (b : C.Elem Γ f') (p : Formula) (t : p.firstOrder) :
    Def V Γ (fun x => Checker.Picks C.view (σ x) (f' x) p) := by
  cases p with
  | ex i p =>
    exact (C.evaluate _ t a).imp
      (C.evaluate p t (σ:=fun x => Function.update (σ x) i (f' x)) (C.update a i b))
  | _ => exact (C.equal b b).congr (fun _ => iff_true_intro rfl)

#print axioms evaluate
end Port
end GapStudy.GapNext.Offset
