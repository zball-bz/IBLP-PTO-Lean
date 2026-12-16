import GapNext.LeafPositions

/-! Isolation survives every legal preparation, including charges that are
not the native terminal charge. Children of one hub retain their relative order. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Pay
variable (h : Pay D n c u k j)
include h

theorem star_order (p : Star (D.copy c u k j) (fresh n c u) x y)
    (q : Star (D.copy c u k j) (fresh n c u) x z) (l : y < z) :
    orig c u y < orig c u z := by
  have cu := h.cu
  by_cases t : z < u
  · rwa [orig_before (l.trans t),orig_before t]
  have b : u ≤ z := by omega
  by_cases e : y < u
  · have a : x < c := by
      rcases h.high_primary q with ⟨a,_⟩|⟨v,w,rfl,rfl,_⟩
      · contradiction
      have := p.lt
      unfold old at *
      split_ifs at * <;> omega
    have v := h.preimage p
    rw [orig_before (p.lt.trans e),orig_before e] at v
    have d : y<c := lt_of_not_ge fun k => (h.avoid v a k).asymm e
    unfold orig
    split_ifs; omega
  unfold orig
  split_ifs; omega

theorem isolate (s : Star (D.copy c u k j) (fresh n c u) x y)
    (l : x < a) (m : a ≤ y) (v : y ≤ b) (lt : a < b) (e : b < fresh n c u) :
    D.copy c u k j 0 a b=0 := by
  have cu := h.cu
  have un := h.un
  have q := s.lt
  unfold Scores.copy
  rcases h.high_primary s with ⟨r,p⟩|⟨i,j',rfl,rfl,p⟩
  · have fixed : c ≤ x ∨ y < c :=
      (le_or_gt c x).imp_right fun k => lt_of_not_ge fun g => (h.avoid p k g).asymm r
    by_cases t : b<u
    · rw [Score.copy_internal t]
      exact h.d.leaf p l m v lt (t.trans un)
    let b' := b-(u-c)
    have r₀ : c ≤ b' := by unfold b'; omega
    have h0 : b'<n := by unfold b' fresh at *;omega
    have e₀ : b=old c u b' := by rw [old_of_ge r₀];unfold b';omega
    rw [e₀]
    rcases fixed with u₀|u₀
    · rw [Score.copy_cross cu (by omega) (by omega) r₀,Score.seam,
        h.d.leaf p l m r.le (m.trans_lt r) un,Nat.min_zero,Nat.zero_min]
    rw [←old_of_lt (u:=u) (m.trans_lt u₀),Score.copy_old cu (by omega),
      Score.updated_frozen (m.trans_lt u₀)]
    exact h.d.leaf p l m (by omega) (by omega) h0
  have dec : i < j' := p.lt
  have lim := p.last
  rcases Neighbour.rect lt.le cu un e with e|⟨d,t,rfl,rfl,z,tn⟩|⟨w,rfl,f,g,h',t⟩
  · have small : j' < c := by
      by_contra z
      rw [old_of_ge (not_lt.mp z)] at v
      omega
    rw [old_of_lt (dec.trans small)] at l
    rw [old_of_lt small] at m v
    rw [Score.copy_internal e]
    exact h.d.leaf p l m v lt (e.trans un)
  · have j₁ := (monotone c u).lt_iff_lt.mp l
    have j₂ := (monotone c u).le_iff_le.mp m
    have j₃ := (monotone c u).le_iff_le.mp v
    have j₄ := (monotone c u).lt_iff_lt.mp lt
    rw [Score.copy_old cu z]
    exact Nat.eq_zero_of_not_pos fun p' => (h.d.low.updated_pos (cu.trans un)).mp p' |>.ne'
      (h.d.leaf p j₁ j₂ j₃ j₄ tn)
  have small : i<c := by
    by_contra d; rw [old_of_ge (not_lt.mp d)] at l;omega
  have m' : c≤j' := by
    by_contra d;rw [old_of_lt (not_le.mp d)] at m;omega
  have j₀ := h.avoid p small m'
  have t₀ := (monotone c u).le_iff_le.mp v
  have w₀ := h.d.leaf p small m' t₀ (by omega) t
  rw [Score.copy_cross cu f g h',Score.seam,
    Nat.eq_zero_of_not_pos (fun e => ((h.d.low.updated_pos (cu.trans un)).mp e).ne' w₀),Nat.min_zero]

theorem next : Diagram (fresh n c u) (D.copy c u k j) :=
  ⟨h.next_ok,fun s => h.only_one s,fun s => h.rise s,
    fun {_ _} s {_ _} => h.isolate s⟩

#print axioms next
end Pay
end GapStudy.GapNext.Leaf

