import Carry.PairStep

/-!
The first missing predecessor after a full point can be used freely.
The limiting order is still the original two-letter 1-Y seed.
-/
namespace OneY.PairPTO.Window.Relax.Neighbour
open Ordinal
variable {r n : ℕ} {D E : Scores}

theorem within {a b} (p : move r a b) : step r a b := by
  suffices h : ∀ {n m D E}, Extend r n D m E → ∃ f, Prep r n D m E f by
    obtain ⟨_,j,q⟩ := p
    obtain ⟨_,v⟩ := h j
    exact ⟨_,_,_,v,q,rfl⟩
  intro n m D E x
  induction x with
  | refl => exact ⟨_,.refl⟩
  | more _ a b d w _ ih =>
    obtain ⟨_,t⟩ := ih
    exact ⟨_,.step t a b (Nat.lt_succ_of_le d) w⟩

theorem access {a} (b : Acc (step r) a) : Acc (move r) a := by
  induction b with
  | intro x _ ih => exact Acc.intro _ fun y e => ih y (within e)

theorem first {x} (a : Acc (move r) x) (b : Acc (test r) x) : b.rank≤a.rank := by
  induction a with
  | intro y h ih =>
    rw [Acc.rank_eq b,Ordinal.iSup_le_iff]
    rintro ⟨z,q⟩
    exact Order.succ_le_iff.mpr ((ih z (forward q) (b.inv q)).trans_lt
      ((Acc.intro y h).rank_lt_of_rel (forward q)))

theorem second {a} (p : Acc (move r) a) (s : Acc (test r) (S a.1,E))
    (h : Track r a.1 a.2 E) : p.rank≤s.rank := by
  induction p generalizing E with
  | intro x _ ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨y,q⟩
    obtain ⟨_,k,b⟩ := lift_move h q
    exact Order.succ_le_iff.mpr ((ih y q (s.inv k) b).trans_lt (s.rank_lt_of_rel k))

noncomputable def rank (r n : ℕ) : Ordinal.{0} := (access (acc r n)).rank

theorem lower (r n : ℕ) : fixed r n ≤ rank r n :=
  first (access (acc r n)) (accTest (acc r n))

theorem upper (r n : ℕ) : rank r n ≤ fixed r (2*n+1) :=
  second (access (acc r n)) (accTest (acc r (S n))) (initial r n)

theorem seed_eq (r : ℕ) : (⨆ n, rank r n)=seedRank (r+2) := by
  rw [←guarded r]
  exact le_antisymm (ciSup_le fun n => (upper _ n).trans (le_ciSup bddAbove_of_small _))
    (ciSup_le fun n => (lower _ n).trans (le_ciSup bddAbove_of_small _))

theorem question (r : ℕ) : ceiling r=seedRank (r+2) ↔
    ∀ n, ∃ m, cost r n ≤ rank r m := by
  rw [only_guard]
  exact ⟨fun h n => by obtain ⟨m,p⟩ := h n;exact ⟨_,p.trans (lower _ m)⟩,
    fun h n => by obtain ⟨m,p⟩ := h n;exact ⟨_,p.trans (upper _ m)⟩⟩

#print axioms lower
#print axioms upper
#print axioms seed_eq
#print axioms question
end OneY.PairPTO.Window.Relax.Neighbour
