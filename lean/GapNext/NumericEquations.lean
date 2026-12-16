import GapNext.NumericInterpreter

/-! All constructor equations for the universal interpreter are a single finite arithmetic requirement. -/
namespace GapStudy.GapNext.Ceiling.Numeric
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Formula Function
open Nat.Partrec (Code)
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {D : (N → Prop) → Prop} {σ : ℕ → N} {ζ : ℕ → N → Prop}
  {i j k n x y z : ℕ} {c d : Code}


noncomputable section
def Simple (R : Raw W) :=
  (∀ x y, Run R (num R 0) x y ↔ y=R.zero) ∧
  (∀ x y, Run R (num R 1) x y ↔ y=R.S x) ∧
  (∀ x y, Run R (num R 2) x y ↔ y=R.left x) ∧
  ∀ x y, Run R (num R 3) x y ↔ y=R.right x

def Composite (R : Raw W) :=
  (∀ a b x y, Run R (build R 4 (R.pair a b)) x y ↔
    ∃ u v, Run R a x u ∧ Run R b x v ∧ y=R.pair u v) ∧
  ∀ a b x y, Run R (build R 6 (R.pair a b)) x y ↔ ∃ u, Run R b x u ∧ Run R a u y

def Iterate (R : Raw W) :=
  (∀ a b x y, Run R (build R 5 (R.pair a b)) (R.pair x R.zero) y ↔ Run R a x y) ∧
  ∀ a b x i y, Run R (build R 5 (R.pair a b)) (R.pair x (R.S i)) y ↔
    ∃ u, Run R (build R 5 (R.pair a b)) (R.pair x i) u ∧ Run R b (R.pair x (R.pair i u)) y

def Search (R : Raw W) :=
  ∀ a x m y, Run R (build R 7 a) (R.pair x m) y ↔ ¬W lessIndex y m ∧ Run R a (R.pair x y) R.zero ∧
    ∀ t, ¬W lessIndex t m → W lessIndex t y → ∃ v, Run R a (R.pair x t) v ∧ v≠R.zero

def Equations (R : Raw W) := Simple R ∧ Composite R ∧ Iterate R ∧ Search R

open Term

theorem simple : Expressed (fun R _ => Simple R) := by
  have z := ((((Term.number 0).run (var 0) (var 1)).equiv ((var 1).eq zero)).all 1).all 0
  have s := ((((Term.number 1).run (var 0) (var 1)).equiv ((var 1).eq (var 0).succ)).all 1).all 0
  have l := ((((Term.number 2).run (var 0) (var 1)).equiv ((var 1).eq (var 0).left)).all 1).all 0
  have r := ((((Term.number 3).run (var 0) (var 1)).equiv ((var 1).eq (var 0).right)).all 1).all 0
  apply (z.and (s.and (l.and r))).iff
  intro N W R σ
  simp (disch := decide) only [Simple,update_self,update_of_ne]

theorem composite : Expressed (fun R _ => Composite R) := by
  have z := ((var 0).pair (var 1))
  have p := (((var 0).run (var 2) (var 4)).and
    (((var 1).run (var 2) (var 5)).and ((var 3).eq ((var 4).pair (var 5)))))
  have t := ((z.build 4).run (var 2) (var 3)).equiv ((p.ex 5).ex 4)
  have c := ((z.build 6).run (var 2) (var 3)).equiv
    ((((var 1).run (var 2) (var 4)).and ((var 0).run (var 4) (var 3))).ex 4)
  apply (((((t.all 3).all 2).all 1).all 0).and ((((c.all 3).all 2).all 1).all 0)).iff
  intro N W R σ
  simp (disch := decide) only [Composite,update_self,update_of_ne]

theorem iterate : Expressed (fun R _ => Iterate R) := by
  have z := ((var 0).pair (var 1)).build 5
  have a := (z.run ((var 2).pair zero) (var 3)).equiv ((var 0).run (var 2) (var 3))
  have v := ((var 1).run ((var 2).pair ((var 3).pair (var 5))) (var 4))
  have t := (z.run ((var 2).pair (var 3).succ) (var 4)).equiv
    (((z.run ((var 2).pair (var 3)) (var 5)).and v).ex 5)
  apply (((((a.all 3).all 2).all 1).all 0).and (((((t.all 4).all 3).all 2).all 1).all 0)).iff
  intro N W R σ
  simp (disch := decide) only [Iterate,update_self,update_of_ne]

theorem search : Expressed (fun R _ => Search R) := by
  have z := ((var 0).build 7).run ((var 1).pair (var 2)) (var 3)
  have t := (((var 0).run ((var 1).pair (var 4)) (var 5)).and ((var 5).eq zero).neg).ex 5
  have p := ((((var 4).rel (var 2) lessIndex).neg).imp (((var 4).rel (var 3) lessIndex).imp t)).all 4
  have h := z.equiv (((var 3).rel (var 2) lessIndex).neg.and
    (((var 0).run ((var 1).pair (var 3)) zero).and p))
  apply ((((h.all 3).all 2).all 1).all 0).iff
  intro N W R σ
  simp (disch := decide) only [Search,ne_eq,update_self,update_of_ne]

theorem equations : Expressed (fun R _ => Equations R) :=
  simple.and (composite.and (iterate.and search))

#print axioms equations
end
end GapStudy.GapNext.Ceiling.Numeric
