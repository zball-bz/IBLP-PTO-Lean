import ZThree.DoubleCoverage

/-! Discard only families outside the selected union. The same
arithmetical structure, the same reals, and the very same WO
counterexamples remain. -/
namespace GapStudy.ThreeSort.Double
open Function
variable {M : Model} {k : Kind} {p q : Front} {ρ η : Env M} {r n m : ℕ}
open Arithmetic OmegaY.PTO.Gap
variable {P : M.F → Prop}

def restrict (M : Model) (P : M.F → Prop) (e : ∃ a, P a) : Model where
  N := M.N
  R := M.R
  F := {x // P x}
  num := M.num
  real := M.real
  fam := let ⟨x,h⟩ := e; ⟨⟨x,h⟩⟩
  pred := M.pred
  lower := M.lower
  upper := fun x y => M.upper x y.val
  real_ext := M.real_ext
  fam_ext := fun {_ _} h => Subtype.ext (M.fam_ext h)

variable {e : ∃ a, P a}

def restore (ρ : Env (restrict M P e)) : Env M := ⟨ρ.n,ρ.r,fun i => (ρ.f i).val⟩

theorem restored (ρ : Env (restrict M P e)) (n : ℕ) : fixed P (restore ρ) n :=
  fun _ _ => Subtype.property _

theorem low_restore (p : Low) (ρ : Env (restrict M P e)) :
    p.eval ρ ↔ p.eval (restore ρ) := by
  induction p generalizing ρ with
  | neg _ ih => exact not_congr (ih _)
  | and _ _ ih jh => exact and_congr (ih _) (jh _)
  | all k p ih => cases k <;> exact forall_congr' fun x => ih (ρ.bind _ x)
  | _ => rfl

theorem restore_top (ρ : Env (restrict M P e)) (x : {u // P u}) :
    restore (ρ.top x)=(restore ρ).top x.val := by
  have h : (fun i => (cons ρ.f x i).val)=cons (restore ρ).f x.val := by
    funext i;cases i <;> rfl
  exact congrArg (Env.mk (M:=M) ρ.n ρ.r) h

theorem read_restore (p : Front) (ρ : Env (restrict M P e)) :
    p.eval ρ ↔ read P (restore ρ) p := by
  induction p generalizing ρ with
  | leaf p => exact low_restore p ρ
  | bind b p ih =>
    have k (x : {u // P u}) : p.eval (ρ.top x) ↔ read P ((restore ρ).top x.val) p := by
      rw [ih,restore_top]
    cases b with
    | false =>
      exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,(k x).mp h⟩,
        fun ⟨x,l,h⟩ => ⟨⟨x,l⟩,(k _).mpr h⟩⟩
    | true => exact ⟨fun h x l => (k ⟨x,l⟩).mp (h _), fun h x => (k x).mpr (h _ x.property)⟩

theorem finds_restore (p : Front) (ρ : Env (restrict M P e)) (k : Kind)
    (u : finds P P (restore ρ) k p) :
    finds (whole _) (whole _) ρ k p := by
  rw [finds_whole]
  obtain ⟨y,l,h⟩ := u
  cases k with
  | num =>
    refine ⟨y,fun n => (h n).trans ?_⟩
    exact (read_restore p (ρ.bind .num n)).symm.trans (p.full_eval _).symm
  | real =>
    refine ⟨⟨y,l⟩,fun n => (h n).trans ?_⟩
    exact (read_restore p (ρ.bind .real n)).symm.trans (p.full_eval _).symm

theorem decides_restore (ρ : Env (restrict M P e)) (k : Kind)
    (u : decides (whole _) ρ k p q) : decides P (restore ρ) k p q := by
  unfold decides at u
  simp only [read_whole] at u
  cases k with
  | num =>
    exact fun x => (read_restore p (ρ.bind .num x)).symm.trans
      ((u x).trans (not_congr (read_restore q (ρ.bind .num x))))
  | real =>
    exact fun x => (read_restore p (ρ.bind .real x)).symm.trans
      ((u x).trans (not_congr (read_restore q (ρ.bind .real x))))

variable {S : ℚ → M.F → Prop}

theorem Layers.submodel [Countable M.N] [Countable M.R] [Countable M.F] (a : Layers M r S)
    (b : Numeric M) (q : Declared.Order) (h : ¬WO M q) :
    ∃ N, Numeric N ∧ DeltaCA N r ∧ ¬WO N q := by
  obtain ⟨f,k⟩ := fair_checks S
  obtain ⟨x,y⟩ := a.named (f 0)
  let w : ∃ a, trace S f a := ⟨x,0,y⟩
  refine ⟨restrict M (trace S f) w,b,?_,h⟩
  intro i p s d l ρ z
  exact finds_restore _ _ _ (a.output k d l (restored ρ _) (decides_restore ρ i z))

#print axioms Layers.submodel
end GapStudy.ThreeSort.Double
