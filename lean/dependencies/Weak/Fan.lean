import GapBridge.TwoExact

/-! The last level of the actual word (1,3,7) has arrows 0→1 and
0→2 only. Its exact two-band price table is reached after a single
paid move and one trim from the width-three initial table. -/
namespace OneY.Weak
open Numeric OneY.Star PairPTO Native Ordinal

def short : ZeroY.Expr := ⟨[1,3,7],by simp [ZeroY.Legal]⟩

def fanWord : GeneratedExpr := ⟨short,3,by
  have h : ExpansionPath (.seed 3) w_1_3_9 := by
    have z := ExpansionPath.single w_1_4 2
    rwa [step0] at z
  exact h.trans (YCertificate.lower _ _ rfl rfl (by decide) (by decide))⟩

def fan : Scores := Scores.initial.copy 1 2 1 0

theorem from_initial : SingleTop.R 2 (3,fan) (start 3) := by
  have d : SingleTop 2 3 Scores.initial 4 fan (Price.old 1 2) :=
    SingleTop.one (c:=1) (u:=2) (k:=1) (j:=0) (by decide) (by decide)
      (by decide) (by decide) (.inr rfl)
  exact ⟨4,fan,_,d,by decide,rfl⟩

set_option maxRecDepth 6000
theorem access : Acc (SingleTop.R 2) (3,fan) := (SingleTop.acc (by decide) 3).inv from_initial
noncomputable def price {x : ℕ × Scores} (u : Acc (SingleTop.R 2) x) := u.rank
local notation "fanRank" => price access

theorem cut_of_rel {x : ℕ × Scores} {n : ℕ} (v : SingleTop.R 2 x (start n))
    (a : Acc (SingleTop.R 2) x) : price a < SingleTop.rank (s:=2) (by decide) n :=
  (SingleTop.acc (s:=2) (by decide) n).rank_lt_of_rel v

theorem top_cut : fanRank < SingleTop.rank (s:=2) (by decide) 3 := by
  exact cut_of_rel from_initial access

set_option maxHeartbeats 4000000

theorem entries :
    (List.range 2).map (fun i => (List.range 3).map (fun x =>
      ((List.range 3).drop x).map (fun y => fan i x y))) =
    [[[1,1,1],[2,2],[3]],[[1,1,1],[2,0],[2]]] := by decide +kernel

theorem read_fan : Reads 2 short fan := by
  intro i x y hi h k
  change y<3 at k
  have d : i=0 ∨ i=1 := by omega
  have t : (x=0 ∧ y=0) ∨ (x=0 ∧ y=1) ∨ (x=0 ∧ y=2) ∨
      (x=1 ∧ y=1) ∨ (x=1 ∧ y=2) ∨ (x=2 ∧ y=2) := by omega
  rcases d with rfl|rfl <;>
    rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    decide +kernel

theorem limited : Shallow 2 short := by
  intro i y hi hy
  change y<3 at hy
  have h : (layers (word short) 2).row.value y = 1 := by
    have d : y=0 ∨ y=1 ∨ y=2 := by omega
    rcases d with rfl|rfl|rfl <;> rfl
  have u := (layers_value_antitone (word short) hi y).trans_eq h
  have l := height_lt (layers (word short) i).row ((layers (word short) i).positive y)
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (l.trans_le u))

theorem top_ok : Capped.ReadsTop 1 3 fan fan := by
  refine ⟨fun _ _ => rfl,?_,fun _ _ _ _ => id⟩
  intro x y l h
  have d : (x=0 ∧ y=1) ∨ (x=0 ∧ y=2) ∨ (x=1 ∧ y=2) := by omega
  rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem aligned {t : GeneratedExpr} {D : Scores} {n : ℕ} (w : t.val.values.length=n)
    (s : Shallow 2 t.val) (r : Reads 2 t.val D)
    (u : Capped.ReadsTop 1 n D D) (a : Acc (SingleTop.R 2) (n,D)) :
    rho t ≤ price a := by
  subst n
  exact Capped.dominate (s:=1) (t:=t) s r u a

theorem rho_le : rho fanWord ≤ fanRank := by
  exact aligned (t:=fanWord) (n:=3) rfl limited read_fan top_ok access

theorem below_fan : rho c < rho fanWord := by
  apply (typein_lt_typein GeneratedLt).mpr
  apply ZeroY.SeqLt.of_first_difference (s:=C.values) (t:=short.values)
    (c:=2) (by decide) (by decide) _ (by decide)
  intro i h
  rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;> rfl

theorem new_bound :
    rho a<rho c ∧ rho c<rho fanWord ∧ rho fanWord≤fanRank ∧
      fanRank<SingleTop.rank (s:=2) (by decide) 3 :=
  ⟨positions.2.2.1,below_fan,rho_le,top_cut⟩

#print axioms entries
#print axioms read_fan
#print axioms new_bound
end OneY.Weak
