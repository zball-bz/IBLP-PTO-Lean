import YNext.SecondMark

/-! Describe the actual image inside a fixed alphabet. The first
boundary of the lowest alphabet is ε₀. In every later alphabet
it is the previous seed, equal to the first power. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}

open IBLP.Shift.AtBlock
open YNext.Tower
variable {f g : Sizes} {a : ℕ} {Z : Diagram}

open YCompare.Flat (root pair)

def firstWidth : ℕ → ℕ
  | 0 => 2
  | _+1 => 1

theorem base_zero : powerAt 0 (firstWidth 0)=root := YCompare.Flat.root_actual.symm

theorem base_succ (d : ℕ) : powerAt (d+1) (firstWidth (d+1))=seedWord (d+2) :=
  Subtype.ext (Numeric.expand_seed_succ _)

theorem floor_bound (d : ℕ) : rho root≤rho (powerAt d (firstWidth d)) := by
  cases d with
  | zero => rw [base_zero]
  | succ d => rw [base_succ];exact (below_seed d).le

theorem above_smaller (b : rho (powerAt d (firstWidth d))<rho s) (m : ℕ) (l : m<d) :
    rho (all.limit m)<rho s := by
  cases d with
  | zero => omega
  | succ d =>
    rw [base_succ] at b
    exact (seedRank_strict.monotone (show m+2≤d+2 by omega)).trans_lt b

theorem hits (s : GeneratedExpr) (a : rho (powerAt d (firstWidth d))<rho s)
    (b : rho s<rho (seedWord (d+2))) :
    translate s=(powers d).write s ((power_source d _).mpr b) := by
  rw [above_eq ((floor_bound d).trans_lt a)]
  let x : Index s all.limit := ⟨d,b.le,above_smaller a⟩
  exact (all.write_at (unbounded s) x).trans
    ((seedPage d).put_old ((power_source d _).mpr b) b.le)

theorem power_lt_seed (d h : ℕ) : rho (powerAt d h)<rho (seedWord (d+2)) :=
  (power_source _ _).mp ⟨h,le_rfl⟩

theorem display_power (a : firstWidth d<h) : translate (powerAt d h)=(initial d h).out := by
  rw [hits _ (powers_grow d a) (power_lt_seed _ _)]
  exact ((powers d).at_cap h _).trans (cap_power _ _)

theorem display_between (a : firstWidth d≤h)
    (l : rho (powerAt d h)<rho s) (v : rho s≤rho (powerAt d (h+1))) :
    ∃ Q, Route (initial d (h+1)) s Q ∧ Q.out=translate s := by
  have b := v.trans_lt (power_lt_seed d (h+1))
  have e := ((powers_grow d).monotone a).trans_lt l
  rw [hits _ e b]
  let x : Index s (powers d).limit :=
    ⟨h+1,v,fun _ g => ((powers_grow d).monotone (Nat.le_of_lt_succ g)).trans_lt l⟩
  rw [Lane.write_at _ _ x]
  exact (initial d (h+1)).written _ v

theorem risen (a : firstWidth d≤h) :
    Shift.R (extraAt d (h+1))<Shift.R (translate (raised (powerAt d h))) := by
  have b := powers_grow d (Nat.lt_succ_self h)
  have l : rho (powerAt d h)<rho (raised (powerAt d h)) := by
    rw [raised_eq];exact Order.lt_succ _
  have v : rho (raised (powerAt d h))≤rho (powerAt d (h+1)) := by
    rw [raised_eq];exact Order.succ_le_iff.mpr b
  obtain ⟨Q,r,k⟩ := display_between a l v
  rw [←k]
  exact clears_extra r (nonempty l)

#print axioms display_power
#print axioms display_between
#print axioms risen
end YNext.Book
