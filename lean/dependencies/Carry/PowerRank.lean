import Carry.UnitDock
import OneYTruth.PairPTO.Exact

/-! A power word already has the rank of the initial table of the
same length, for at least two bands. Neither direction takes a
supremum over initial widths. -/
namespace OneY.PairPTO.Window.Relax.Cap
open Ordinal Priority Native Numeric
variable {r H n : ℕ} {D E : Scores} {M : Prices}

theorem cappedMatch (r H n : ℕ) :
    Match r n (seed r H) (seed r H) (fun _ _ t => t) := by
  have layer (i) (h : i<r) : seed r H i=Scores.initial i := by
    funext x y;simp [seed,h,Scores.initial]
  refine ⟨⟨?_,?_⟩,rfl,?_⟩
  · intro i l
    rcases (Nat.le_of_lt_succ l).eq_or_lt with e|e
    · subst i
      constructor
      · intro x _;simp [seed]
      · intro x y q d;simp [seed,q.ne];omega
      · intro x y q d;simp [seed,q.ne];omega
      · intro x y z h k j;simp [seed,h.ne,k.ne,(h.trans k).ne]
    rw [layer _ e]
    exact (Scores.initial_valid (r+1) n).layer l
  · intro i j x y ij l _ _ _
    rw [layer i (by omega)];rfl
  intro i l;rw [layer i l]
  exact (firstMatch r n).part l

theorem usual {z : ℕ × Scores} (a : Acc (test r) z) (h : Match r z.1 D z.2 M) :
    Acc (R (r+1)) (z.1,D) := by
  induction a generalizing D M with
  | intro z u ih =>
    constructor
    rintro ⟨m,F⟩ p
    obtain ⟨G,T,q,b⟩ := h.forth p
    exact ih (m,G) q b

theorem under_power (hr : 0<r) (H n : ℕ) :
    rank true r H n < rho (powerWord (r+1) (H+1)) := by
  let z := (n,seed r H)
  have a : Acc (test r) z := by rw [← all_test];exact frame true r H n
  have m := cappedMatch r H n
  have b : Acc (R (r+1)) z := usual a m
  have u : rank true r H n = b.rank :=
    (shiftRank (all_test r) (frame true r H n) a).trans ((bisim b a m).symm)
  obtain ⟨t,d,q⟩ := Mixed.enter hr H n
  let v : GeneratedExpr := ⟨t,r+2,
    (Numeric.ExpansionPath.single _ (H+1)).trans (Numeric.path_of_strictDescent d)⟩
  exact u.trans_lt ((Mixed.rank_le hr (s:=v) b q).trans_lt
    ((rho_lt_iff v (powerWord (r+1) (H+1))).mpr d))

theorem power_exact (hr : 0<r) (H : ℕ) :
    roundRank (Nat.zero_lt_succ r) (H+2)=rho (powerWord (r+1) (H+1)) := by
  refine le_antisymm ?_ (power_le_round (native_pays _) _ _)
  rw [normal_lub]
  exact ciSup_le fun n => (under_power hr H n).le

theorem fixed_power (hr : 0<r) (H : ℕ) :
    fixed r (H+2)=rho (powerWord (r+1) (H+1)) :=
  (finite _ _).trans (power_exact hr H)

#print axioms cappedMatch
#print axioms under_power
#print axioms power_exact
#print axioms fixed_power
end OneY.PairPTO.Window.Relax.Cap
