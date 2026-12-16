import Carry.Guard

/-!
A bisimulation, for every finite initial width, of the original
geometric rounds and the rounds with the ancestor restriction.
-/
namespace OneY.PairPTO.Window.Relax
open Ordinal
variable {r n m : ℕ} {D E F G : Scores} {M : Prices} {e : ℕ → ℕ}

theorem Match.forthScript (h : Match r n D E M)
    (q : Scores.Prepare (r+1) n D m F e) :
    ∃ G T, Kept r n E m G ∧ Match r m F G T := by
  induction q with
  | refl => exact ⟨_,_,.refl,h⟩
  | step _ cu un hk p ih =>
    obtain ⟨G,T,b,d⟩ := ih
    obtain ⟨t,P,l,o,a⟩ := d.forward cu un hk p
    exact ⟨_,_,.step b cu un hk l o,a⟩

theorem Match.backScript (h : Match r n D E M)
    (q : Kept r n E m G) :
    ∃ F T e, Scores.Prepare (r+1) n D m F e ∧ Match r m F G T := by
  induction q with
  | refl => exact ⟨_,_,_,.refl,h⟩
  | step _ cu un hk p ok ih =>
    obtain ⟨F,T,e,b,d⟩ := ih
    obtain ⟨t,P,l,a⟩ := d.backward cu un hk p ok
    exact ⟨_,_,_,.step b cu un hk l,a⟩

theorem Match.forth (h : Match r n D E M)
    (q : R (r+1) (m,F) (n,D)) :
    ∃ G T, test r (m,G) (n,E) ∧ Match r m F G T := by
  change Scores.Round (r+1) n D m F at q
  obtain ⟨l,F,e,b,lt,rfl⟩ := q
  obtain ⟨G,T,u,d⟩ := h.forthScript b
  exact ⟨_,_,⟨_,u,lt⟩,d.trim lt.le⟩

theorem Match.back (h : Match r n D E M)
    (q : test r (m,G) (n,E)) :
    ∃ F T, R (r+1) (m,F) (n,D) ∧ Match r m F G T := by
  obtain ⟨l,b,lt⟩ := q
  obtain ⟨F,T,e,u,d⟩ := h.backScript b
  exact ⟨F,T,⟨_,_,_,u,lt,rfl⟩,d.trim (Nat.le_of_lt lt)⟩

theorem accTest {a : ℕ × Scores} (h : Acc (step r) a) : Acc (test r) a := by
  induction h with
  | intro a _ ih => exact Acc.intro _ fun b t => ih b (sub t)

theorem dominates {a : ℕ × Scores} (h : Acc (step r) a) (b : Acc (test r) a) :
    b.rank ≤ h.rank := by
  induction h with
  | intro a ha ih =>
    rw [Acc.rank_eq b,Ordinal.iSup_le_iff]
    rintro ⟨c,q⟩
    exact Order.succ_le_iff.mpr ((ih c (sub q) (b.inv q)).trans_lt
      ((Acc.intro a ha).rank_lt_of_rel (sub q)))

theorem bisim {a : ℕ × Scores} (h : Acc (R (r+1)) a)
    (b : Acc (test r) (a.1,E)) (d : Match r a.1 a.2 E M) :
    h.rank = b.rank := by
  induction h generalizing E M with
  | intro a ha ih =>
    apply le_antisymm
    · rw [Acc.rank_eq (Acc.intro a ha),Ordinal.iSup_le_iff]
      rintro ⟨⟨m,F⟩,q⟩
      obtain ⟨G,T,t,u⟩ := d.forth q
      exact Order.succ_le_iff.mpr ((ih (m,F) q (b.inv t) u).trans_lt
        (b.rank_lt_of_rel t))
    rw [Acc.rank_eq b,Ordinal.iSup_le_iff]
    rintro ⟨⟨m,G⟩,q⟩
    obtain ⟨F,T,t,u⟩ := d.back q
    exact Order.succ_le_iff.mpr ((ih (m,F) t (b.inv q) u).symm.trans_lt
      ((Acc.intro a ha).rank_lt_of_rel t))

noncomputable def fixed (r n : ℕ) : Ordinal.{0} := (accTest (acc r n)).rank

theorem finite (r n : ℕ) : fixed r n = roundRank (Nat.zero_lt_succ r) n :=
  (bisim (a:=start n) (round_accessible (Nat.zero_lt_succ r) n)
    (accTest (acc r n)) (firstMatch r n)).symm

theorem cheaper (r n : ℕ) : fixed r n ≤ cost r n :=
  dominates (acc r n) (accTest (acc r n))

theorem guarded (r : ℕ) : (⨆ n : ℕ, fixed r n)=seedRank (r+2) := by
  simp_rw [finite]
  exact le_antisymm (ciSup_le fun n => (roundRank_lt _ n).le)
    ((rounds_lub (Nat.zero_lt_succ r)).2 (by rintro _ ⟨n,rfl⟩;exact le_ciSup bddAbove_of_small n))

theorem only_guard (r : ℕ) : ceiling r = seedRank (r+2) ↔
    ∀ n, ∃ N, cost r n ≤ fixed r N := by
  simp_rw [finite]
  exact question r

#print axioms bisim
#print axioms finite
#print axioms guarded
#print axioms only_guard
end OneY.PairPTO.Window.Relax
