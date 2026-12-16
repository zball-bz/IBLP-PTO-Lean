import GapNext.LeafRule

/-! Lift a high edge back to its unique original pair. An operation cannot start
strictly after its left endpoint and cover the isolated right endpoint. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


def orig (c u x : ℕ) := if x<u then x else x-(u-c)

theorem orig_old (l : c < u) (x : ℕ) : orig c u (old c u x)=x := by
  unfold orig old
  split_ifs <;> omega

theorem orig_before (l : x < u) : orig c u x=x := if_pos l

theorem monotone (c u : ℕ) : StrictMono (old c u) := fun _ _ h => old_strict h

namespace Pay
variable (h : Pay D n c u k j)
include h

theorem avoid (s : Star D n x y) (l : x < c) (r : c ≤ y) : u < y :=
  lt_of_not_ge fun w => h.live.ne' (h.d.leaf s l r w h.cu h.un)

theorem high_primary (s : Star (D.copy c u k j) (fresh n c u) x y) :
    (y < u ∧ Star D n x y) ∨
    (∃ v w, x=old c u v ∧ y=old c u w ∧ Star D n v w) := by
  have q := s.hit
  unfold Scores.copy at q
  rcases Neighbour.rect s.lt.le h.cu h.un s.last with l|⟨v,w,rfl,rfl,a,b⟩|⟨w,rfl,b,m,d,_⟩
  · rw [Score.copy_internal l] at q
    exact .inl ⟨l,s.lt,l.trans h.un,q⟩
  · rw [Score.copy_old h.cu a,Score.updated_above (Nat.le_of_lt_succ h.band)] at q
    exact .inr ⟨_,_,rfl,rfl,(monotone c u).lt_iff_lt.mp s.lt,b,q⟩
  rw [Score.copy_cross h.cu b m d, Score.seam, h.up_cap,Nat.zero_min,Nat.zero_min] at q
  exact (lt_irrefl _ q).elim

theorem preimage (s : Star (D.copy c u k j) (fresh n c u) x y) :
    Star D n (orig c u x) (orig c u y) := by
  rcases h.high_primary s with ⟨l,q⟩ |⟨v,w,rfl,rfl,q⟩
  · rwa [orig_before l,orig_before (s.lt.trans l)]
  rwa [orig_old h.cu,orig_old h.cu]

theorem only_one (s : Star (D.copy c u k j) (fresh n c u) x y) :
    D.copy c u k j 1 x y = 1 := by
  unfold Scores.copy
  rcases h.high_primary s with ⟨l,q⟩|⟨v,w,rfl,rfl,q⟩
  · rw [Score.copy_internal l,h.d.cap q]
  rw [Score.copy_old h.cu q.lt.le,Score.updated_above (Nat.le_of_lt_succ h.band),h.d.cap q]

theorem height_shift (v : x < n) :
    D.copy c u k j 0 (old c u x) (old c u x) =
      if Score.branch (D 0) c k 0 x then D 0 x x+1 else D 0 x x := by
  rw [Scores.copy,Score.copy_old h.cu le_rfl,Score.updated]
  by_cases e : Score.branch (D 0) c k 0 x
  · have a : D 0 c c ≤ D 0 x x := by
      rcases e.2.1.lt_or_eq with l|rfl
      · exact e.2.2.trans (h.d.low.strict l v).le
      exact le_rfl
    rw [if_pos ⟨e,a⟩,if_pos e,h.d.rise (h.higher e.1)]
    omega
  rw [if_neg (fun k => e k.1),if_neg e]

theorem rise (s : Star (D.copy c u k j) (fresh n c u) x y) :
    D.copy c u k j 0 y y = D.copy c u k j 0 x x+1 := by
  rcases h.high_primary s with ⟨l,q⟩|⟨v,w,rfl,rfl,q⟩
  · rw [Scores.copy,Score.copy_internal l,Score.copy_internal (s.lt.trans l),h.d.rise q]
  rw [h.height_shift q.last,h.height_shift (q.lt.trans q.last),h.d.rise q]
  have l := h.tier q
  split_ifs <;> first | rfl | tauto

#print axioms high_primary
#print axioms rise
end Pay
end GapStudy.GapNext.Leaf

