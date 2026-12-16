import Carry.Meter

/-!
Every fixed meter below the first two-letter limit is harmless, even
when the choice of the next value is deferred to a later preparation.
-/
namespace OneY.PairPTO.Window.Relax.Meter
open Ordinal
variable {I : Type} {L : I → I → Prop} {x : I}

theorem grows (L : I → I → Prop) (x : I) (r : ℕ) : StrictMono (fun n => rank L r n x) := by
  intro n m h
  have q : move L r (x,start n) (x,start m) := ⟨m,.refl,h⟩
  exact (access (L:=L) (acc r m) x).rank_lt_of_rel q

theorem gate (h : Acc L x) (e : h.rank < seedRank 2) :
    ∃ N, ∀ n, N≤n → h.rank<fixed 0 n := by
  rw [←guarded 0] at e
  have l : ∃ k, h.rank<fixed 0 k := by
    by_contra! b
    exact e.not_ge (ciSup_le b)
  obtain ⟨k,d⟩ := l
  refine ⟨k,fun n z => ?_⟩
  rw [finite] at d ⊢
  exact d.trans_le ((roundRank_strict _).monotone z)

theorem eventually (h : Acc L x) (e : h.rank < seedRank 2) :
    ∃ N, ∀ r n, N≤n → rank L r n x=roundRank (Nat.zero_lt_succ r) n := by
  obtain ⟨k,d⟩ := gate h e
  refine ⟨k+2,?_⟩
  intro r n kn
  obtain ⟨H,rfl⟩ : ∃ H, n=H+2 := ⟨n-2,by omega⟩
  exact (unchanged r H h (d _ (by omega))).trans (finite _ _)

theorem sup (r : ℕ) (h : Acc L x) (e : h.rank < seedRank 2) :
    (⨆ n, rank L r n x)=seedRank (r+2) := by
  obtain ⟨k,z⟩ := eventually h e
  apply le_antisymm
  · apply ciSup_le
    intro n
    have a : rank L r n x ≤ rank L r (max k n) x := (grows L x r).monotone (le_max_right _ _)
    rw [z _ _ (le_max_left k n)] at a
    exact a.trans (roundRank_lt _ _).le
  rw [←guarded r]
  refine ciSup_le fun n => ?_
  have a : fixed r n ≤ rank L r n x :=
    lower_bound (access (L:=L) (acc r n) x) (accTest (acc _ _))
  exact a.trans (le_ciSup bddAbove_of_small _)

theorem flat (r : ℕ) (h : Acc L x) (e : h.rank < seedRank 2) :
    ceiling r=seedRank (r+2) ↔ ∀ n, ∃ m, cost r n ≤ rank L r m x := by
  refine ⟨?_,fun b => le_antisymm ?_ (Stamp.lower r)⟩
  · intro equal n
    by_contra! b
    have t : seedRank (r+2)≤cost r n := by
      rw [←sup r h e];exact ciSup_le fun m => (b m).le
    exact ((small r (n+1) n (by omega) (by omega)).trans (strict _ _)).not_ge (equal.le.trans t)
  rw [←exact_sup,←sup r h e]
  apply ciSup_le
  intro n
  obtain ⟨m,t⟩ := b n
  exact t.trans (le_ciSup bddAbove_of_small m)

#print axioms eventually
#print axioms sup
#print axioms flat
end OneY.PairPTO.Window.Relax.Meter
