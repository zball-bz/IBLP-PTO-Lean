import GapNext.TwinLaw

/-! Relocation of the upper band and preservation of heights. If the payer lies inside a star then it is an upper child paying only the bottom row. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Twin
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

namespace Move
variable (H : Move D u c k j)
include H
theorem un : u<u+1 := by have := H.lt;omega
theorem live : 0<D 0 c u := H.toFire.low H.d.valid
theorem next_ok : (D.copy c u k j).Valid 2 (u+(u-c)+1) := H.toFire.valid H.d.valid

theorem higher (l : 0<k) : Star D (u+1) c u := by
  have := H.tier
  obtain rfl : k=1 := by omega
  exact ⟨H.lt,Nat.lt_succ_self _,(Nat.succ_pos _).trans_le H.fee⟩

theorem zero (l : 0<k) : j=0 := by
  have f := H.fee
  have := H.tier
  rw [show k=1 by omega,H.d.cap (H.higher l)] at f
  omega

theorem child (e : Star D (u+1) x c) : k=0 ∧ j=0 := by
  have h := H.d.low_child e H.lt H.un
  have v := H.d.rise e
  have l := H.d.low.diag (e.lt.trans e.last)
  rcases Nat.eq_zero_or_pos k with rfl|p
  · have := H.fee
    omega
  have := H.d.full (H.higher p)
  omega

theorem up_cap : Score.cap (D 1) u k j 1=0 := by
  rcases Nat.eq_zero_or_pos k with rfl|p
  · rfl
  rw [H.zero p,show k=1 by have := H.tier;omega]
  rfl

theorem inside (e : Star D (u+1) x y) (a : x<c) (b : c≤y) :
    Star D (u+1) x c := by
  rcases b.lt_or_eq with t|rfl
  · exact (H.d.narrow e a t (H.d.reach t.le (Nat.le_of_lt_succ e.last) H.un H.live)).1
  exact e

theorem forced (e : Star D (u+1) x y) (a : x<c) (b : c≤y) : k=0 ∧ j=0 :=
  H.child (H.inside e a b)

end Move
namespace Charge
variable (H : Charge D u c k j)
include H
theorem block (s : Second (u+1) D z) (e : c≤z) (l : z<u) (p : 0<D 0 z u) :
    k=0 ∧ j=0 := by
  rcases e.lt_or_eq with f|rfl
  · rcases Nat.eq_zero_or_pos k with rfl|t
    · have h := H.localCheap s l H.un p f.le
      have := H.fee
      omega
    exact False.elim (p.ne' (H.d.no_third s (H.higher t) f l))
  obtain ⟨_,_,g⟩ := s
  exact H.child g.last

end Charge
namespace Move
variable (H : Move D u c k j)
include H
theorem full_seam {x : ℕ} (a : c<x) (b : x<u) (w : 0<k) : D 0 x u < D 0 c c := by
  rcases Nat.eq_zero_or_pos (D 0 x u) with e|e
  · rw [e]
    exact H.d.low.diag (H.lt.trans H.un)
  obtain ⟨t,p,_⟩ := H.d.narrow (H.higher w) a b e
  exact lt_of_le_of_lt (H.d.low_child t b H.un) p

theorem old_child (e : Star D (u+1) x y) (l : y<b) (v : b<u+1) :
    Score.updated (D 0) c u k 0 y b ≤ 1 := by
  have a := H.d.low_child e l v
  unfold Score.updated
  split
  · next p =>
    have g := H.higher p.1.1
    have z := H.d.low.diag (H.lt.trans H.un)
    have t : D 0 c c=1 := by omega
    rcases p.1.2.1.lt_or_eq with r|rfl
    · have s := H.d.small g t (r.trans l) (Nat.le_of_lt_succ v)
      rw [H.d.tiny s t r l] at p
      omega
    exact False.elim (p.1.1.ne (H.child e).1.symm)
  exact a

theorem tier_iff (e : Star D (u+1) x y) :
    Score.branch (D 0) c k 0 x ↔ Score.branch (D 0) c k 0 y := by
  have m := H.d.rise e
  by_cases p : D 0 c c ≤ D 0 x y
  · exact H.d.low.branch_iff e.lt.le e.last p
  rw [H.d.full e] at p
  apply iff_of_false
  · rintro ⟨_,l,z⟩
    rcases l.lt_or_eq with v|rfl
    · exact p (z.trans (H.d.low.strict v (e.lt.trans e.last)).le)
    exact p le_rfl
  rintro ⟨a,l,z⟩
  rcases l.lt_or_eq with f|rfl
  · have := H.d.low.strict f e.last
    omega
  exact a.ne (H.child e).1.symm

theorem high_primary (s : Star (D.copy c u k j) (u+(u-c)+1) x y) :
    (y < u ∧ Star D (u+1) x y) ∨
    (∃ v w, x=old c u v ∧ y=old c u w ∧ Star D (u+1) v w) := by
  have q := s.hit
  unfold Scores.copy at q
  rw [show u+(u-c)+1=u+1+(u-c) by omega] at s
  rcases Neighbour.rect s.lt.le H.lt H.un s.last with l|⟨v,w,rfl,rfl,a,b⟩|⟨w,rfl,b,m,d,_⟩
  · rw [Score.copy_internal l] at q
    exact .inl ⟨l,s.lt,l.trans H.un,q⟩
  · rw [Score.copy_old H.lt a,Score.updated_above (Nat.le_of_lt_succ H.tier)] at q
    exact .inr ⟨_,_,rfl,rfl,(monotone c u).lt_iff_lt.mp s.lt,b,q⟩
  rw [Score.copy_cross H.lt b m d, Score.seam, H.up_cap,Nat.zero_min,Nat.zero_min] at q
  exact (lt_irrefl _ q).elim

theorem preimage (s : Star (D.copy c u k j) (u+(u-c)+1) x y) :
    Star D (u+1) (orig c u x) (orig c u y) := by
  rcases H.high_primary s with ⟨l,q⟩ |⟨v,w,rfl,rfl,q⟩
  · rwa [orig_before l,orig_before (s.lt.trans l)]
  rwa [orig_old H.lt,orig_old H.lt]

theorem only_one (s : Star (D.copy c u k j) (u+(u-c)+1) x y) :
    D.copy c u k j 1 x y = 1 := by
  unfold Scores.copy
  rcases H.high_primary s with ⟨l,q⟩|⟨v,w,rfl,rfl,q⟩
  · rw [Score.copy_internal l,H.d.cap q]
  rw [Score.copy_old H.lt q.lt.le,Score.updated_above (Nat.le_of_lt_succ H.tier),H.d.cap q]

theorem height_shift (v : x < u+1) :
    D.copy c u k j 0 (old c u x) (old c u x) =
      if Score.branch (D 0) c k 0 x then D 0 x x+1 else D 0 x x := by
  rw [Scores.copy,Score.copy_old H.lt le_rfl,Score.updated]
  by_cases e : Score.branch (D 0) c k 0 x
  · have a : D 0 c c ≤ D 0 x x := by
      rcases e.2.1.lt_or_eq with l|rfl
      · exact e.2.2.trans (H.d.low.strict l v).le
      exact le_rfl
    rw [if_pos ⟨e,a⟩,if_pos e,H.d.rise (H.higher e.1)]
    omega
  rw [if_neg (fun k => e k.1),if_neg e]

theorem rise (s : Star (D.copy c u k j) (u+(u-c)+1) x y) :
    D.copy c u k j 0 y y = D.copy c u k j 0 x x+1 := by
  rcases H.high_primary s with ⟨l,q⟩|⟨v,w,rfl,rfl,q⟩
  · rw [Scores.copy,Score.copy_internal l,Score.copy_internal (s.lt.trans l),H.d.rise q]
  rw [H.height_shift q.last,H.height_shift (q.lt.trans q.last),H.d.rise q]
  have l := H.tier_iff q
  split_ifs <;> first | rfl | tauto

#print axioms rise
end Move

end Twin
end GapStudy.GapNext.Leaf
