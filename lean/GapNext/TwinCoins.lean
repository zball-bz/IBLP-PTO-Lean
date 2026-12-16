import GapNext.TwinMass

/-! Only a charge at a second child can duplicate a term of the ordinal sum for a fixed earlier child. The inserted term is strictly smaller and is absorbed on the left. -/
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
namespace Move
variable (H : Move D u c k j)
include H

theorem prefix_pair (e : Pair (u+(u-c)+1) (D.copy c u k j) a t z) (h : z<u) :
    Pair (u+1) D a t z := by
  obtain ⟨f,last,v,g⟩ := e
  have s := last.hit
  have r := f.hit
  rw [Scores.copy,Score.copy_internal h] at g s
  rw [Scores.copy,Score.copy_internal (v.trans h)] at r
  exact ⟨⟨f.lt,v.trans (h.trans H.un),r⟩,⟨last.lt,h.trans H.un,s⟩,v,g⟩

theorem old_pair (e : Pair (u+(u-c)+1) (D.copy c u k j)
    (old c u a) (old c u t) (old c u z)) (l : c≤z) :
    Pair (u+1) D a t z := by
  rcases H.pair_source e with ⟨f,_⟩|⟨_,_,_,h,q,p,m⟩
  · rw [old_of_ge l] at f
    omega
  exact (monotone c u).injective h ▸ (monotone c u).injective q ▸ (monotone c u).injective p ▸ m

theorem no_middle (q : t<c) (r : c<z) (e : Pair (u+1) D a t z) : False := by
  obtain ⟨_,_,w⟩ := H.d.narrow e.last (e.first.lt.trans q) r
    (H.d.reach r.le (Nat.le_of_lt_succ e.last.last) H.un H.live)
  exact (H.d.reach q.le r.le e.last.last e.low).ne' (w e.first.lt q)

end Move

namespace Billing
variable {G : Book} (H : Billing G D u c k j) (F : G.fits (u+1) D)
include H F

theorem left_coin (l : z<u) (a t : ℕ) :
    G.coin (u+(u-c)+1) (D.copy c u k j) a t z≤G.coin (u+1) D a t z := by
  apply G.coin_le
  intro e
  have p := H.prefix_pair e l
  exact ⟨p,(H.updated F).left ⟨_,_,p⟩ l⟩

theorem old_coin (l : c≤z) (a t : ℕ) :
    G.coin (u+(u-c)+1) (D.copy c u k j) (old c u a) (old c u t) (old c u z)≤
      G.coin (u+1) D a t z := by
  apply G.coin_le
  intro e
  have p := H.old_pair e l
  exact ⟨p,(H.updated F).right ⟨_,_,p⟩⟩

theorem absorb (f : a<c) (l : t<c) :
    G.coin (u+(u-c)+1) (D.copy c u k j) a t c+
      G.coin (u+(u-c)+1) (D.copy c u k j) a t u≤G.coin (u+1) D a t c := by
  have p := H.old_coin F le_rfl a t
  rw [old_of_lt f,old_of_lt l,old_of_ge le_rfl,Nat.add_sub_of_le H.lt.le] at p
  apply (add_le_add le_rfl p).trans
  by_cases h : Pair (u+(u-c)+1) (D.copy c u k j) a t c
  · have r := H.prefix_pair h H.lt
    rw [G.coin_equal h,G.coin_equal r]
    have m := (isNormal_opow one_lt_omega0).strictMono ((H.updated F).payer ⟨_,_,r⟩)
    exact (add_of_omega0_opow_le m le_rfl).le
  rw [Book.coin,if_neg h,zero_add]

#print axioms absorb
end Billing
end Twin
end GapStudy.GapNext.Leaf
