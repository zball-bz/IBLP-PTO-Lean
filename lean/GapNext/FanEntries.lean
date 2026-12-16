import GapNext.FanNative

/-! Exact classification of the possible upper links in every finite member of the six-letter fundamental sequence. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Fan
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

namespace Six
open OneY OneY.Numeric Native Blocks
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

theorem at_front (p : x<3) (s : Star (chart n) (cols n) x y) : x=0 ∧ y=1 := by
  obtain ⟨z,e,l,q,t,r⟩ := initial (i:=1) p s.lt.le s.last
  have a := s.hit
  rw [r] at a
  have f := s.lt
  have g : x<z := by omega
  have v : x=0 ∧ z=1 := by
    rcases (show x=0 ∨ x=1 ∨ x=2 by omega) with rfl|rfl|rfl <;>
      rcases (show z=1 ∨ z=2 ∨ z=3 ∨ z=4 by omega) with rfl|rfl|rfl|rfl <;>
      first | omega | exact False.elim (by exact (lt_irrefl 0) a)
  omega

theorem high (s : Star (chart n) (cols n) x y) : (x=0 ∧ y=1) ∨ ∃m, x=3+off m ∧ y=4+off m := by
  rcases lt_or_ge x 3 with v|v
  · exact .inl (at_front v s)
  have e := s.lt
  have p := s.hit
  rw [read s.last] at p
  obtain ⟨m,z,q,r,rfl⟩ := decompose (v.trans e.le)
  have l : 3+off m≤x := le_of_not_gt (fun t => p.ne' (early v t q r))
  exact .inr ⟨m,by omega,by omega⟩

theorem front_zero (p : 1≤x) (q : x<3) (l : x<y) (v : y<cols n) :
    chart n 0 x y ≤ 1 ∧ (3≤y → chart n 0 x y=0) := by
  obtain ⟨z,e,w,b,t,r⟩ := initial (i:=0) q l.le v
  rw [r]
  have g : x<z := by omega
  rcases (show z=2 ∨ z=3 ∨ z=4 by omega) with rfl|rfl|rfl
  · rw [show x=1 by omega]
    exact ⟨le_rfl,fun _ => by omega⟩
  all_goals rcases (show x=1 ∨ x=2 by omega) with rfl|rfl <;>
    exact ⟨Nat.zero_le _,fun _ => rfl⟩

theorem child (p : 4+off m < b) (v : b<cols n) : chart n 0 (4+off m) b≤1 := by
  rw [read v]
  obtain ⟨l,z,i,j,rfl⟩ := decompose (by omega : 3≤b)
  have f : m+1≤l := by change 4+m*2<z+l*2 at p;omega
  have w := succ_cut (by decide : 3<5) m
  have g : 4+off m<3+off (m+1) := by rw [w]; exact Nat.add_lt_add_right (by decide : 4<5) _
  rw [previous g i j f, fence_score (fence bad 0 (m+1)) (by omega) g
    (Nat.add_le_add_right i _) (Nat.add_le_add_right j.le _),w]
  apply (min_le_left _ _).trans
  rw [end_seam bad 0 m (by decide) (by decide)]
  apply (min_le_right _ _).trans
  rw [raised,if_neg]
  · exact le_rfl
  rintro ⟨_,x⟩
  exact (show ¬2≤1 by decide) x

#print axioms high
#print axioms child
end Six
end Fan
end GapStudy.GapNext.Leaf

