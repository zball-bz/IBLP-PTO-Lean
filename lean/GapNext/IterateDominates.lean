import GapNext.IterateContains

/-! The order type of the specification's universal presentation bounds the entire declared-order spectrum. -/
namespace GapStudy.GapNext.Iterate.Spec
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function Geo Ordinal
open Nat.Partrec (Code)
open scoped Classical
open Ceiling
open Ceiling.Universal (hit hit_pr S length entry entry_pr digit value_digit edge)
variable {N : Type} {W : ℕ → N → N → Prop}
  {i j k e n b x y z u v w : ℕ} {f g : ℕ → ℕ}

noncomputable section
variable (T : Spec)

open Universal (Dom prior decr)
open Thin.Bare
variable (e : Reliable T)
variable (Q : Declared.Order)

/- The rank comparison uses the proper extension argument of
   OneYTruth/ACA/GuardRank.lean, WO-PTO-Lean b4dc246 (Apache-2.0),
   with arbitrary declared domains and separately certified nodes. -/
theorem instance_bound (p : proves T.theory Q) :
    Q.otp ≤ (T.witness e).otp := by
  letI : IsWellOrder ℕ (T.order S) := T.ordinary e
  letI : IsWellOrder (Dom Q) (prior Q) := Q.wo
  have rank (a : Dom Q) : ∀ (k : ℕ) (t : ℕ → Dom Q) (x : ℕ),
      t k=a → decr Q (k+1) t → T.stores Q (k+1) t x →
      typein (prior Q) a ≤ typein (T.order S) x := by
    induction a using Q.wo.wf.induction with
    | h a ih =>
      intro k t x e d r
      apply le_of_forall_lt
      intro o l
      obtain ⟨b,rfl⟩ := typein_surj (prior Q) (l.trans (typein_lt_type _ _))
      have q := (typein_lt_typein (prior Q)).mp l
      let s (i : ℕ) := if i<k+1 then t i else b
      have old : ∀ i, i<k+1 → s i=t i := fun _ f => if_pos f
      have new : s (k+1)=b := if_neg (lt_irrefl _)
      have down : decr Q (k+2) s := by
        intro i m
        by_cases h : i<k
        · rw [old _ (by omega),old _ (by omega)]
          exact d _ (by omega)
        obtain rfl : i=k := by omega
        rw [new,old _ (by omega),e]
        exact q
      obtain ⟨y,w⟩ := T.contains Q p s down
      exact (ih _ q (k+1) s y new down w).trans_lt
        ((typein_lt_typein (T.order S)).mpr (T.extend Q r w old))
  change type (prior Q)≤type (T.order S)
  apply le_of_forall_lt
  intro o l
  obtain ⟨a,rfl⟩ := typein_surj (prior Q) l
  have v : decr Q 1 (fun _ => a) := by intro i h;omega
  obtain ⟨x,h⟩ := T.contains Q p _ v
  exact (rank a 0 _ _ rfl v h).trans_lt (typein_lt_type _ _)


theorem bound : pto T.theory ≤ (T.witness e).otp :=
  pto_le fun Q h => T.instance_bound e Q h

#print axioms bound
end
end GapStudy.GapNext.Iterate.Spec
