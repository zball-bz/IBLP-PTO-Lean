import Weak.Fan

/-! A lower three-column table, represented by the generated word
(1,3,5). An actual lower-band move from the previous table. -/
namespace OneY.Weak.Twin
open Numeric OneY.Star PairPTO Native Ordinal

def smaller : GeneratedExpr := ⟨w_1_3_5,3,by
  have h : ExpansionPath (.seed 3) w_1_3_9 := by
    have z := ExpansionPath.single w_1_4 2
    rwa [step0] at z
  exact h.trans lower1⟩

def dual : Scores := fan.copy 1 2 0 1

theorem next : SingleTop.R 2 (3,dual) (3,fan) := by
  have d : SingleTop 2 3 fan 4 dual (Price.old 1 2) :=
    SingleTop.one (c:=1) (u:=2) (k:=0) (j:=1) (by decide) (by decide)
      (by decide) (by decide) (.inl (by decide))
  exact ⟨4,dual,_,d,by decide,rfl⟩
theorem ok : Acc (SingleTop.R 2) (3,dual) := access.inv next
theorem strict {x y} (rel : SingleTop.R 2 x y)
    (a : Acc (SingleTop.R 2) x) (b : Acc (SingleTop.R 2) y) :
    price a < price b := b.rank_lt_of_rel rel
theorem under : price ok < price access := strict next ok access

set_option maxRecDepth 6000
set_option maxHeartbeats 8000000
theorem entries :
    (List.range 2).map (fun i => (List.range 3).map (fun x =>
      ((List.range 3).drop x).map (fun y => dual i x y))) =
    [[[1,1,1],[2,1],[2]],[[1,1,1],[2,0],[2]]] := by decide +kernel

theorem read_dual : Reads 2 w_1_3_5 dual := by
  intro i x y hi h k
  change y<3 at k
  have d : i=0 ∨ i=1 := by omega
  have t : (x=0 ∧ y=0) ∨ (x=0 ∧ y=1) ∨ (x=0 ∧ y=2) ∨
      (x=1 ∧ y=1) ∨ (x=1 ∧ y=2) ∨ (x=2 ∧ y=2) := by omega
  rcases d with rfl|rfl <;>
    rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    decide +kernel

theorem limited : Shallow 2 w_1_3_5 := by
  intro i y hi hy
  change y<3 at hy
  have h : (layers (word w_1_3_5) 2).row.value y = 1 := by
    have d : y=0 ∨ y=1 ∨ y=2 := by omega
    rcases d with rfl|rfl|rfl <;> rfl
  have u := (layers_value_antitone (word w_1_3_5) hi y).trans_eq h
  have l := height_lt (layers (word w_1_3_5) i).row ((layers (word w_1_3_5) i).positive y)
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (l.trans_le u))

theorem top_ok : Capped.ReadsTop 1 3 dual dual := by
  refine ⟨fun _ _ => rfl,?_,fun _ _ _ _ => id⟩
  intro x y l h
  have d : (x=0 ∧ y=1) ∨ (x=0 ∧ y=2) ∨ (x=1 ∧ y=2) := by omega
  rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem bound : rho smaller ≤ price ok :=
  aligned (t:=smaller) (n:=3) rfl limited read_dual top_ok ok

theorem small_step : rho c < rho smaller := by
  apply (typein_lt_typein GeneratedLt).mpr
  apply ZeroY.SeqLt.of_first_difference (s:=C.values) (t:=w_1_3_5.values)
    (c:=2) (by decide) (by decide) _ (by decide)
  intro i h
  rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;> rfl

theorem small_rank : rho a < price ok :=
  (positions.2.2.1.trans small_step).trans_le bound

#print axioms entries
#print axioms read_dual
#print axioms under
#print axioms small_rank
end OneY.Weak.Twin
