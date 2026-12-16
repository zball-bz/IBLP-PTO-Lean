import GapBridge.YTopRank

/-!
# A three-column upper bound for the entire proposed ladder

The only extra top payment allowed in this theorem is row zero.
The upper comparison word is the Pascal lift of [1,2,3].
-/
namespace OneY.PairPTO.Capped
open Numeric Native Pascal OneY.Star
variable {s : ℕ} {t : ZeroY.Expr}

theorem exact_scores {x y : ℕ} (xy : x ≤ y) (l : y < t.values.length) :
    scores (word (up t)) 0 x y = x+1 := by
  let M := level (word (up t)) 0
  have ht : M.height x = x := exact_height (xy.trans_lt l)
  have diag : score M x x = x+1 := by rw [score_diag,ht]
  change score M x y = x+1
  rcases xy.eq_or_lt with e|h
  · subst y; exact diag
  have r := M.root_height (r:=x) (c:=y) (by
    have hy : M.height y = y := exact_height l
    omega)
  have v : M.height (M.rootAt x y) = M.rootAt x y :=
    exact_height ((M.rootAt_le _ _).trans_lt l)
  have p := ((M.rootAt_eq_iff_path (c:=y) ht).mp (v.symm.trans r)).resolve_right h.ne
  have b := (score_iff M h.ne).mpr p
  have d := (score_valid M _).bound h l
  omega

theorem lift_small (a : Small s t) : Small (s+1) (up t) := by
  constructor
  · intro i y hi hy
    rw [length] at hy
    cases i with
    | zero => omega
    | succ i =>
      unfold level word
      have eq := mountain_up t i
      change (mountain (layers (YCertificate.base (up t)) (i+1)).row _).height y = 0
      rw [eq]
      exact a.shallow (by omega) hy
  · intro i x y hi xy hy
    rw [length] at hy
    cases i with
    | zero => exact exact_scores xy hy
    | succ i =>
      have eq : level (word (up t)) (i+1) = level (word t) i := mountain_up _ _
      rw [scores,eq]
      exact a.low _ x y (by omega) xy hy
  · intro y hy
    rw [length] at hy
    have eq : level (word (up t)) (s+1) = level (word t) s := mountain_up _ _
    rw [eq]
    exact a.cap _ hy

def triple : ZeroY.Expr := ⟨[1,2,3],by simp [ZeroY.Legal]⟩

theorem tiny : Small 0 triple := by
  constructor
  · intro i y hi hy
    change y < 3 at hy
    have v : (layers (word triple) 1).row.value y = 1 := by
      have h : y = 0 ∨ y = 1 ∨ y = 2 := by omega
      rcases h with rfl|rfl|rfl <;> rfl
    have l := (layers_value_antitone (word triple) hi y).trans_eq v
    have h := height_lt (layers (word triple) i).row ((layers (word triple) i).positive y)
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h.trans_le l))
  · intros;omega
  · intro y hy
    change y < 3 at hy
    have h : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    rcases h with rfl|rfl|rfl <;> decide +kernel

def three : GeneratedExpr :=
  ⟨up triple,3,by
    have p : ExpansionPath (.seed 3) w_1_3_9 := by
      have h := ExpansionPath.single w_1_4 2
      rwa [step0] at h
    exact p.trans (YCertificate.lower _ _ rfl rfl (by decide +kernel) (by decide +kernel))⟩

theorem ceiling (q : ℕ) : Small (q+1) (iter q three).val := by
  induction q with
  | zero => exact lift_small tiny
  | succ q ih => rw [iter_succ];exact lift_small ih

theorem three_bound (q : ℕ) :
    rho (iter q three) ≤ SingleTop.rank (s:=q+2) (by omega) 3 := by
  have h := rank_le _ (ceiling q)
  rw [len_iter] at h
  exact h

theorem control_lt : rho c < rho three := by
  apply (Ordinal.typein_lt_typein GeneratedLt).mpr
  apply ZeroY.SeqLt.of_first_difference (s:=C.values) (t:=(up triple).values)
    (c:=2) (by decide) (by decide +kernel) _ (by decide +kernel)
  intro i hi
  rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;> rfl

theorem upper (q : ℕ) :
    rho (proposal q) < SingleTop.rank (s:=q+2) (by omega) 3 :=
  ((window q).2.2.1.trans (inc q control_lt)).trans_le (three_bound q)

#print axioms upper
end OneY.PairPTO.Capped
