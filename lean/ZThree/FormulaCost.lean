import ZThree.Relativize

/-! Formula grades now read the actual membership language of the
selected model, including arbitrary finite alternations of bounded
quantifiers surrounding positive-depth subformulas. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
open OneY.PairPTO.ACA.Second Formula
open OmegaY.PTO.Gap.Thin
variable {M : Model} {D : Basis M} {W : Scope D}
    {X : Type} {τ : Input D X} {σ : X → ℕ → Obj D}
    {x : X → Obj D} {p : Formula} {b : Bool} {j r : ℕ}

def Marked (W : Scope D) (τ : Input D X) (σ : X → ℕ → Obj D) :=
  ∀ i, Mark W τ (fun z => σ z i)

theorem Marked.const (ρ : ℕ → Obj D) (h : ∀ i, W.has (ρ i)) :
    Marked W τ (fun _ => ρ) := fun _ => Mark.const (h _)

theorem Marked.updateValue (s : Marked W τ σ) (j : ℕ) (h : Mark W τ x) :
    Marked W τ (fun w => update (σ w) j (x w)) := by
  intro i
  by_cases e : i=j
  · simp only [e,update_self];exact h
  simp only [update_of_ne e];exact s i

theorem Marked.bind (s : Marked W τ σ) (j : ℕ) :
    Marked W (extra τ) (fun w => update (σ w.1) j w.2) :=
  Marked.updateValue (σ:=fun w => σ w.1) (fun i => (s i).fst) _ (Mark.snd W τ)

variable [Adequate D]

theorem plain_val (k : Matrix true p) (a : Marked W τ σ) :
    Plain W τ (fun w => Val p (σ w)) := by
  induction k generalizing X with
  | eq i j => exact Plain.eq (a i) (a j)
  | mem i j => exact Plain.mem (a i) (a j)
  | neg _ ih => exact (ih a).neg
  | both _ _ ih jh => exact (ih a).and (jh a)
  | exists' _ e => cases e
  | @bd q i j ne _ ih =>
    simp only [Val,bounded,bel,Formula.Real,update_self,update_of_ne ne.symm]
    exact Plain.some (R:=fun w y => Val q (update (σ w) i y)) false (a j) (ih (a.bind i))

theorem FormulaAt.grade (u : Schemas W r) (h : FormulaAt b j p) (l : j ≤ r)
    (a : Marked W τ σ) : Grade W b j τ (fun w => Holds W (σ w) p) := by
  induction h generalizing X with
  | basic k b i =>
    exact ((plain_val k a).grade b i).congr fun _ e =>
      (bounded_absolute k (fun i => (a i).active e)).symm
  | neg _ ih => exact (ih l a).neg
  | both _ _ ih jh => exact (u.rules _ l).both (ih l a) (jh l a)
  | step c _ ih => exact (ih (by omega) a).shift c
  | @free i q k _ ih =>
    exact (u.rules i (by omega)).unbound (R:=fun w y => Holds W (update (σ w) k y) q)
      (ih l (a.bind k))
  | @limit b i q k m n _ ih =>
    refine ((u.rules i l).some (R:=fun w y => Holds W (update (σ w) k y) q)
      false (a m) (ih l (a.bind k))).congr ?_
    intro x e
    simp only [Part,Bool.false_eq_true,if_false,bounded,bel,Holds,update_self,update_of_ne n.symm]
    exact exists_congr fun y => (and_iff_right_of_imp
      fun g => Scope.down ((a m).active e) g.1).symm

theorem FormulaAt.unary (u : Schemas W r) (h : FormulaAt b j p) (l : j ≤ r)
    (ρ : ℕ → Member W) (i : ℕ) :
    Grade W b j (OneArg D) (fun x => Holds W (update (Subtype.val ∘ ρ) i x) p) :=
  h.grade u l ((Marked.const _ (fun i => (ρ i).property)).updateValue i (Mark.id W))

theorem FormulaAt.binary (u : Schemas W r) (h : FormulaAt b j p) (l : j ≤ r)
    (ρ : ℕ → Member W) (i k : ℕ) :
    Grade W b j (TwoArgs D)
      (fun x => Holds W (update (update (Subtype.val ∘ ρ) i x.1) k x.2) p) :=
  h.grade u l (((Marked.const _ (fun i => (ρ i).property)).updateValue i
    (Mark.left W)).updateValue k (Mark.right W))

#print axioms FormulaAt.grade
#print axioms FormulaAt.binary
end GapStudy.ThreeSort.Local.Obj
