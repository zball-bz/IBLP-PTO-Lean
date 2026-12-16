import Carry.Absorb

/-! A single strict comparison at a given width is necessary and
sufficient. There is no demand for an infinite family of proofs that
a row eventually stabilizes. -/
namespace OneY.PairPTO.Window.Relax.Meter
open Ordinal
open scoped Ordinal
variable {r n m H : ℕ}

theorem minimum (r n H : ℕ) :
    min (cost (r+1) n) (fixed (r+1) (H+2)) ≤ entry (r+1) n (H+2) := by
  have v := mul_le_mul_right (min_le_right (cost (r+1) n) (fixed (r+1) (H+2))) ω
  rw [Pause.fixed_point] at v
  exact horizon (acc (r+1) n) (accTest (acc (r+1) (H+2)))
    (access (L:=test (r+1)) (acc (r+1) n) (start (H+2))) (min_le_left _ _) v

theorem full {r n m : ℕ} : entry r n m≤cost r n :=
  bounded (access (L:=test r) (acc r n) (start m)) (acc r n)

theorem cross (r n H : ℕ) : entry (r+1) n (H+2)<fixed (r+1) (H+2) ↔
    cost (r+1) n<fixed (r+1) (H+2) := by
  constructor
  · intro h
    exact (min_lt_iff.mp ((minimum r n H).trans_lt h)).resolve_right (fun p => p.ne rfl)
  exact fun l => full.trans_lt l

theorem finish {r n H : ℕ} (h : entry (r+1) n (H+2)<fixed (r+1) (H+2)) :
    ∀ k, H+2≤k → entry (r+1) n k=cost (r+1) n := by
  have v := minimum r n H
  rw [min_eq_left ((cross _ _ _).mp h).le] at v
  exact fun k l => le_antisymm full (v.trans (monotone _ _ l))

theorem at_row (r n : ℕ) : Stable (r+1) n ↔
    ∃ H, entry (r+1) n (H+2)<fixed (r+1) (H+2) := by
  rw [settle,←guarded]
  simp_rw [cross]
  constructor
  · intro l
    obtain ⟨k,b⟩ := Ordinal.lt_iSup_iff.mp l
    refine ⟨k,b.trans ?_⟩
    rw [finite,finite]
    exact roundRank_strict _ (by omega)
  rintro ⟨H,p⟩
  exact Ordinal.lt_iSup_iff.mpr ⟨_,p⟩

theorem target (r : ℕ) : ceiling (r+1)=seedRank (r+3) ↔
    ∀ n, ∃ H, entry (r+1) n (H+2)<fixed (r+1) (H+2) := by
  simp_rw [←at_row]
  exact criterion (r+1)

theorem failure (h : ceiling (r+1) ≠ seedRank (r+3)) :
    ∃ n, ∀ N H, n≤N →
      fixed (r+1) (H+2) ≤ entry (r+1) N (H+2) ∧
      entry (r+1) N (H+2) ≤ fixed (r+1) N * fixed (r+1) (H+2) + fixed (r+1) N := by
  obtain ⟨n,s⟩ := alternative h
  refine ⟨n+2,?_⟩
  intro N H l
  have e := (s N (by omega)).1
  rw [at_row] at e
  push Not at e
  obtain ⟨k,rfl⟩ : ∃ k,N=k+2 := ⟨N-2,by omega⟩
  exact ⟨e H,bound (r+1) k (accTest (acc (r+1) (H+2)))⟩

#print axioms minimum
#print axioms cross
#print axioms target
#print axioms failure
end OneY.PairPTO.Window.Relax.Meter
