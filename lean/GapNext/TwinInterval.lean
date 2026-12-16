import GapNext.TwinMove

/-! Positive low contacts still form intervals after copying. A contact through the seam must reach the terminal column on the earlier table. -/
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

theorem old_of_large (p : u≤x) (v : x<u+(u-c)+1) :
    ∃ y, x=old c u y ∧ c≤y ∧ y<u+1 := by
  have := H.lt
  exact ⟨x-(u-c),by rw [old_of_ge (by omega)];omega,by omega,by omega⟩

theorem across (a : x<u) (b : c≤y) (v : y<u+1) (p : 0<D.copy c u k j 0 x (old c u y)) :
    0<D 0 x u := by
  rcases lt_or_ge x c with e|e
  · rw [←old_of_lt (u:=u) e,H.old_live (e.le.trans b)] at p
    exact H.d.chain e.le H.lt.le H.un (H.d.reach e.le b v p) H.live
  rw [Scores.copy,Score.copy_cross H.lt e a b,Score.seam] at p
  exact p.trans_le ((min_le_left _ _).trans (min_le_right _ _))

theorem seam_live (r : c≤x) (a : x<u) (b : c≤y) (v : y<u+1)
    (l : 0<D 0 x u) (z : 0<Score.cap (D 0) u k j 0) :
    0<D.copy c u k j 0 x (old c u y) := by
  rw [Scores.copy,Score.copy_cross H.lt r a b,Score.seam]
  exact lt_min (lt_min z l) ((H.d.reach b (Nat.le_of_lt_succ v) H.un H.live).trans_le
    Score.updated_ge)

theorem interval (_ : x<y) (v : y<u+(u-c)+1) (p : 0<D.copy c u k j 0 x y) (f : x<t) (q : t<y) :
    0<D.copy c u k j 0 x t := by
  rcases lt_or_ge y u with w|w
  · rw [Scores.copy,Score.copy_internal w] at p
    rw [Scores.copy,Score.copy_internal (q.trans w)]
    exact H.d.interval (f.trans q) (w.trans H.un) p f q
  obtain ⟨v',rfl,b,l⟩ := H.old_of_large w v
  rcases lt_or_ge t u with h|h
  · rw [Scores.copy,Score.copy_internal h]
    exact H.d.interval (f.trans h) H.un (H.across (f.trans h) b l p) f h
  obtain ⟨z,rfl,a,s⟩ := H.old_of_large h (q.trans v)
  have m := (monotone c u).lt_iff_lt.mp q
  rcases lt_or_ge x u with g|g
  · rcases lt_or_ge x c with e|e
    · rw [←old_of_lt (u:=u) e] at f p ⊢
      have d := (monotone c u).lt_iff_lt.mp f
      exact (H.old_live d.le).mpr (H.d.interval (d.trans m) l
        ((H.old_live (d.trans m).le).mp p) d m)
    apply H.seam_live e g a s (H.across g b l p)
    rw [Scores.copy,Score.copy_cross H.lt e g b,Score.seam] at p
    exact p.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨i,rfl,_⟩ := H.old_of_large g (f.trans (q.trans v))
  have d := (monotone c u).lt_iff_lt.mp f
  exact (H.old_live d.le).mpr (H.d.interval (d.trans m) l ((H.old_live (d.trans m).le).mp p) d m)

end Move
namespace Charge
variable (H : Charge D u c k j)
include H
theorem no_cross (s : Second (u+1) D z) (a : c≤z) (l : z<u) (b : u≤x)
    (v : x<u+(u-c)+1) : D.copy c u k j 0 z x=0 := by
  obtain ⟨y,rfl,e,f⟩ := H.old_of_large b v
  exact Nat.eq_zero_of_not_pos fun p => by
    obtain ⟨rfl,rfl⟩ := H.block s a l (H.across l e f p)
    rw [Scores.copy,Score.copy_cross H.lt a l e,Score.seam,
      show Score.cap (D 0) u 0 0 0=0 from rfl,Nat.zero_min,Nat.zero_min] at p
    omega

#print axioms no_cross
end Charge
end Twin
end GapStudy.GapNext.Leaf
