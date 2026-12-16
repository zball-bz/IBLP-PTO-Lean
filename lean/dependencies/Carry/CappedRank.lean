import Carry.Cap

/-! The exact rank at width H+2, for either game, is the limit
of arbitrary-width, H-capped initializations. -/
namespace OneY.PairPTO.Window.Relax.Cap
open Ordinal Priority
variable {r H n m c u k i x y p l : ℕ} {D E : Scores} {g : Bool}

theorem down {x : ℕ × Scores}
    (a : Acc (plays g false r) x) (s : Small r x.1 x.2)
    (t : Small r x.1 D) (v : Below r x.1 D x.2) :
    Acc (plays g false r) (x.1,D) := by
  induction a generalizing D with
  | intro x h ih =>
    constructor
    intro y u
    obtain ⟨G,p,d,f,b⟩ := back u t s v
    exact ih (y.1,G) (subplay p) f d b

theorem frame (g : Bool) (r H n : ℕ) :
    Acc (plays g false r) (n,seed r H) := by
  obtain ⟨E,u,s,v⟩ := simulate r H n g
  exact down ((reachable g r (H+2)).inv u) s (seed_small ..) v

noncomputable def rank (g : Bool) (r H n : ℕ) := (frame g r H n).rank

theorem grows (g : Bool) (r H : ℕ) : StrictMono (rank g r H) := by
  intro n m h
  have u : plays g false r (n,seed r H) (m,seed r H) := ⟨_,.refl,h⟩
  exact (frame g r H m).rank_lt_of_rel u

theorem less (g : Bool) (r H n : ℕ) : rank g r H n < best g r (H+2) := by
  obtain ⟨E,u,s,v⟩ := simulate r H n g
  rw [both]
  have a := reachable g r (H+2)
  exact (second (frame g r H n) (safe (a.inv u)) (seed_small ..) s v).trans_lt
    ((Priority.first (a.inv u) _).trans_lt (a.rank_lt_of_rel u))

theorem exact (g : Bool) (r H : ℕ) :
    best g r (H+2) = ⨆ n, rank g r H n := by
  rw [both]
  apply le_antisymm
  · rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨y,p⟩
    obtain ⟨s,v⟩ := after p
    let a := reachable g r (H+2)
    have t := frame g r H y.1
    have b : (a.inv p).rank ≤ rank g r H y.1 :=
      (second (a.inv p) (safe t) s (seed_small ..) v).trans (Priority.first t (safe t))
    exact (Order.succ_le_iff.mpr (b.trans_lt (grows g r H (Nat.lt_succ_self _)))).trans
      (le_ciSup bddAbove_of_small _)
  exact ciSup_le fun i => (less g r H i).le.trans (both _ _ _).le

theorem free_lub (r H : ℕ) :
    cost r (H+2) = ⨆ n, rank false r H n :=
  (free r _).symm.trans (exact false _ _)

theorem normal_lub (r H : ℕ) :
    roundRank (Nat.zero_lt_succ r) (H+2) = ⨆ n, rank true r H n :=
  (finite r _).symm.trans ((original r _).symm.trans (exact true _ _))

#print axioms frame
#print axioms exact
#print axioms normal_lub
end OneY.PairPTO.Window.Relax.Cap
