import GapNext.CheckerProof

/-! Number names and witness names are disjoint. A witness always depends on strictly earlier names, even in a nonstandard model. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N U : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {V : ℕ → U → U → Prop} {Y : N → U} {σ τ : ℕ → N}
  {e r x y z t a b m n : N} {i j k l : ℕ} {p q : Formula} {C : Schema}


structure Arithmetic (R : Raw W) : Prop extends Numeric.Genuine R where
  prior : ∀ x, x=R.zero ∨ ∃ y, R.S y=x

theorem arithmetic [Nonempty N] {D : (N → Prop) → Prop} (h : ModelOf paBase W D) (R : Raw W) :
    Arithmetic R := by
  obtain ⟨S,_,_,_,p,_⟩ := h.pa
  obtain rfl := Numeric.unique S R
  exact ⟨Numeric.good h _,p⟩

theorem pair_inj (h : R.pair x y=R.pair z t) : x=z ∧ y=t := by
  have a := congrArg R.left h
  have b := congrArg R.right h
  rw [R.left_pair,R.left_pair] at a
  rw [R.right_pair,R.right_pair] at b
  exact ⟨a,b⟩

theorem tuple_same (d : tuple R k σ=tuple R k τ) (q : i<k) : σ i=τ i := by
  rw [←coord_tuple R σ q,←coord_tuple R τ q,d]

namespace Arithmetic
variable (A : Arithmetic R)
include A

theorem lt_step (x : N) : W lessIndex x (R.S x) :=
  not_not.mp ((A.succ x x).not.mpr (A.ord.irrefl x))

theorem nz (x : N) : R.S x≠R.zero :=
  fun e => A.zero x (e ▸ A.lt_step x)

theorem inj (e : R.S x=R.S y) : x=y := by
  apply A.ord.trichotomous x y
  · exact fun p => (A.succ x y).mpr p (e.symm ▸ A.lt_step y)
  exact fun p => (A.succ y x).mpr p (e ▸ A.lt_step x)

theorem lt_left (h : W lessIndex (R.pair x y) z) : W lessIndex x z := by
  rcases (show W lessIndex x (R.pair x y) ∨ x=R.pair x y from
      or_iff_not_imp_right.mpr fun p => by
        by_contra q
        exact p (A.ord.trichotomous _ _ q (R.left_le x y))) with l|l
  · exact A.ord.trans _ _ _ l h
  exact l.symm ▸ h

theorem lt_right (h : W lessIndex (R.pair x y) z) : W lessIndex y z := by
  by_contra p
  by_cases e : W lessIndex y (R.pair x y)
  · exact p (A.ord.trans _ _ _ e h)
  have t := A.ord.trichotomous _ _ e (R.right_le x y)
  exact p (t.symm ▸ h)

theorem numeral_inj (e : Numeric.num R i=Numeric.num R j) : i=j := by
  rcases lt_trichotomy i j with p|p|p
  · exact (A.ord.irrefl _ (e ▸ (A.order _ _).mpr p)).elim
  · exact p
  exact (A.ord.irrefl _ (e.symm ▸ (A.order _ _).mpr p)).elim

theorem numer_inj (e : numer R x=numer R y) : x=y := (pair_inj (A.inj e)).2
theorem distinct (e : numer R x=C.fresh R p σ) : False :=
  A.nz _ (pair_inj (A.inj e)).1.symm
theorem witness_unique (a : p∈C.nodes) (b : q∈C.nodes)
    (e : C.fresh R p σ=C.fresh R q τ) :
    p=q ∧ ∀ i<C.arity, σ i=τ i := by
  have ⟨f,g⟩ := pair_inj (A.inj e)
  exact ⟨C.inject a b (A.numeral_inj (A.inj f)),fun _ h => tuple_same g h⟩

theorem smaller (e : W lessIndex (tuple R k σ) t) (f : i<k) :
    W lessIndex (σ i) t := by
  induction k generalizing σ i with
  | zero => omega
  | succ k ih =>
    rw [tuple_step] at e
    cases i with
    | zero => exact A.lt_left e
    | succ i => exact ih (σ:=σ ∘ Nat.succ) (i:=i) (A.lt_right e) (Nat.lt_of_succ_lt_succ f)

theorem earlier (C : Schema) (p : Formula) (σ : ℕ → N) (f : i<C.arity) :
    W lessIndex (σ i) (C.fresh R p σ) :=
  A.smaller (A.lt_right (A.lt_step _)) f

#print axioms earlier
end Arithmetic
end GapStudy.GapNext.Ceiling.Checker
