import ZThree.MoreTracks

/-! First-order evaluation over an arbitrary restricted domain,
with both membership and the canonical order in the language.
Quantifier-free clauses are meaningful also on the empty domain.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} {S : Space D} {a t : Obj D}
    {X : Type} {W : Scope D} {τ : Input D X}
    {σ : X → ℕ → Obj D} {F : X → Obj D → Prop}

def Eval (P : Obj D → Prop) (ρ : ℕ → Obj D) : Clause → Prop
  | .eq i j => ρ i=ρ j
  | .mem i j => mem (ρ i) (ρ j)
  | .earlier i j => before (ρ i) (ρ j)
  | .and p q => Eval P ρ p ∧ Eval P ρ q
  | .neg p => ¬ Eval P ρ p
  | .ex i p => ∃ y, P y ∧ Eval P (update ρ i y) p

theorem eval_on (S : Space D) (ρ : ℕ → Obj D) (p : Clause) :
    Eval (Inside S) ρ p ↔ On S ρ p := by
  induction p generalizing ρ with
  | eq | mem | earlier => rfl
  | neg _ ih => exact not_congr (ih _)
  | and _ _ ih jh => exact and_congr (ih _) (jh _)
  | ex _ _ ih => exact exists_congr fun _ => and_congr Iff.rfl (ih _)

def Region (a : Obj D) (P : Obj D → Prop) (x : Obj D) := mem x a ∧ P x

theorem region_fixed {P : Obj D → Prop} (h : ∀ x, P x → mem x a) :
    Region a P = P := funext fun x => propext (and_iff_right_of_imp (h x))

variable [Adequate D]

theorem guard_up (u : Plain W (extra τ) (fun w => F w.1 w.2)) :
    Plain W (extra (extra τ)) (fun w => F w.1.1 w.2) :=
  u.comp (((Subst.fst W τ).trans (Subst.fst W (extra τ))).bind (Mark.snd _ _))

theorem eval_plain (h : W.has a) (u : Plain W (extra τ) (fun w => F w.1 w.2))
    (p : Clause) (l : Marked W τ σ) :
    Plain W τ (fun x => Eval (Region a (F x)) (σ x) p) := by
  induction p generalizing X with
  | eq i j => exact Plain.eq (l i) (l j)
  | mem i j => exact Plain.mem (l i) (l j)
  | earlier i j => exact Plain.before (l i) (l j)
  | neg _ ih => exact (ih u l).neg
  | and _ _ ih jh => exact (ih u l).and (jh u l)
  | ex i p ih =>
    have k := ih (F:=fun w : X × Obj D => F w.1) (guard_up u) (l.bind i)
    have t := Plain.some (R:=fun x y => F x y ∧ Eval (Region a (F x)) (update (σ x) i y) p)
      false (Mark.const h) (u.and k)
    exact t.congr fun _ => exists_congr fun _ => and_assoc.symm

theorem eval_below (a : W.has (level S)) (ρ : X → ℕ → Obj D)
    (x : X → Obj D) (t : Mark W τ x) (l : Marked W τ ρ) (p : Clause) :
    Plain W τ (fun w => Eval (Region (level S) (fun z => before z (x w))) (ρ w) p) :=
  eval_plain a (F:=fun w z => before z (x w)) (Plain.before (Mark.snd W τ) t.fst) p l

#print axioms eval_plain
end GapStudy.ThreeSort.Local.Obj
