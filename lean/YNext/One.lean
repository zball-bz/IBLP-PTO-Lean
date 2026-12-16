import YNext.Upper
import YNext.Read

/-! Calibration of the four-row iBLP diagram I[0][1] against the
actual 1-Y seed [1,3].  The proof uses no external BMS equality.
Both directions include quantitative bounds at finite inputs. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

open WF030 Chart
open OneY.PairPTO (rho seedWord seedRank powerWord roundRank rounds_lub)
open OneY.PairPTO.Native

theorem power_reads (n : ℕ) :
    Read (n+1) (powerWord 1 n) (fs (Stair.layer (n+1)) n) := by
  have ord := Stair.path (n+1)
  have p := fs_path (sound030.ofPath ord) n
  have a := Stair.audit (n+1)
  have hi : Bounded (n+1) (power 1 n) := by
    intro j e
    rw [power_length] at e
    rw [power_height (Nat.zero_lt_succ 0) (Nat.le_of_lt_succ e)]
    exact e.le
  refine ⟨ord.trans p,a.descend ord p,power_shallow _ _,hi,?_⟩
  change ∃ f, Display _ (power 1 n).values.length (n+1) f (parents (power 1 n))
  rw [power_length]
  apply display_start
  intro t j i l _ eq
  have e : t < (level (word (power 1 n)) 0).height j :=
    (level _ _).parent_source eq
  rw [power_height (Nat.zero_lt_succ 0) (Nat.le_of_lt_succ l)] at e
  obtain ⟨m,rfl⟩ : ∃ m, j=m+1 := ⟨j-1,by omega⟩
  have top : parents (power 1 n) t (m+1) = some m :=
    power_parent (Nat.zero_lt_succ 0) (by omega) (Nat.le_of_lt_succ e)
  rw [top] at eq
  rw [Option.some.inj eq]

theorem finite_lower (n : ℕ) :
    rho (powerWord 1 n) ≤ R (fs (Stair.layer (n+1)) n) ∧
    R (fs (Stair.layer (n+1)) n) < R (op four (n+2)) := by
  have a := power_reads n
  have u := YCompare.read _ (advance (Nat.zero_lt_succ n)) a (sound030.ofPath a.1)
  refine ⟨u,?_⟩
  rw [expand_op (by decide)]
  have pos : 0<(Stair.layer (n+1)).length := by
    have v := Stair.size (n+1)
    have w := Stair.start_ge (n+1+1)
    omega
  exact YCompare.fs_lt (sound030.ofPath (Stair.path (n+1))) (List.ne_nil_of_length_pos pos) _

theorem lower : seedRank 2 ≤ R four := by
  have v := sound030.ofPath Stair.four_path
  apply le_of_forall_lt
  intro α g
  obtain ⟨_,n,m⟩ := YCompare.source_step (s:=seedWord 2) g
  have t : α≤rho (powerWord 1 n) := m
  obtain ⟨b,h⟩ := finite_lower n
  exact (t.trans b).trans_lt (h.trans (step_lt v ⟨by decide,_,rfl⟩))

theorem one : R four = seedRank 2 := le_antisymm upper lower

theorem address :
    R (fromLimit 0 [1]) = rho (seedWord 2) ∧
    (seedWord 2).val.values=[1,3] ∧
    @Ordinal.type _ (priorTo four) (order_below Stair.four_path) = rho (seedWord 2) :=
  ⟨(congrArg R from01).trans one,rfl,(strict_rank Stair.four_path).trans one⟩

theorem all_widths (m : ℕ) : roundRank (s:=1) (by decide) m < R four :=
  (OneY.PairPTO.roundRank_lt _ m).trans_eq one.symm

#print axioms power_reads
#print axioms finite_lower
#print axioms lower
#print axioms one
#print axioms address
#print axioms all_widths
end YNext
