import GapNext.TwinCoins

/-! Every surviving star carries no more mass than its preimage. The mass strictly drops at a high payment to a later, overlapping sibling. -/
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

open Classical
namespace Billing
variable {G : Book} (H : Billing G D u c k j) (F : G.fits (u+1) D)
include H F

theorem old_mass (s : Star D (u+1) a t) :
    G.mass (u+(u-c)+1) (D.copy c u k j) (old c u a) (old c u t)≤G.mass (u+1) D a t := by
  let g := G.coin (u+(u-c)+1) (D.copy c u k j) (old c u a) (old c u t)
  apply total_shift _ H.lt.le (fun _ l _ => H.old_coin F l.le a t)
  rcases lt_or_ge t c with r|r
  · have f := s.lt.trans r
    rw [old_of_lt f,old_of_lt r,total_succ,total_succ]
    let w := G.coin (u+(u-c)+1) (D.copy c u k j) a t
    have z : total w u=total w (c+1) := by
      apply total_flat H.lt
      intro z m l
      unfold w
      rw [Book.coin,if_neg]
      exact fun e => H.no_middle r m (H.prefix_pair e l)
    rw [z,total_succ,add_assoc]
    exact add_le_add (total_compare (fun _ p => H.left_coin F (p.trans H.lt) a t)) (H.absorb F f r)
  have z : total g (u+1)=1 := by
    apply total_flat (Nat.zero_le _)
    intro z _ l
    unfold g
    rw [Book.coin,if_neg]
    intro e
    have q := e.lt
    rw [old_of_ge r] at q
    omega
  rw [z]
  exact total_inc _ (Nat.zero_le _)

theorem remaining (l : c≤t) (p : t<u) (a : ℕ) :
    G.mass (u+(u-c)+1) (D.copy c u k j) a t≤total (G.coin (u+1) D a t) u := by
  unfold Book.mass
  apply le_trans _ (total_compare (fun z h => H.left_coin F h a t))
  apply le_of_eq
  apply total_flat (by omega)
  intro z f _
  rw [Book.coin,if_neg]
  intro e
  rcases H.pair_source e with ⟨m,_⟩|⟨_,v,_,_,rfl,_,_⟩
  · omega
  unfold old at l p
  split at l <;> split at p <;> omega

theorem left_mass (s : Star D (u+1) a t) (l : t<u) :
    G.mass (u+(u-c)+1) (D.copy c u k j) a t≤G.mass (u+1) D a t := by
  rcases lt_or_ge t c with h|h
  · have p := H.old_mass F s
    rwa [old_of_lt (s.lt.trans h),old_of_lt h] at p
  exact (H.remaining F h l a).trans (total_inc _ H.un.le)

theorem loses (e : Pair (u+1) D c t u) :
    G.mass (u+(u-c)+1) (D.copy c u k j) c t<G.mass (u+1) D c t := by
  apply (H.remaining F e.first.lt.le e.lt c).trans_lt
  rw [Book.mass,total_succ]
  exact lt_add_of_pos_right _ (G.coin_plus e)

#print axioms loses
end Billing
end Twin
end GapStudy.GapNext.Leaf
