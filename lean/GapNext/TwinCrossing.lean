import GapNext.TwinFront

/-! Every contact between two distinct three-column blocks has low score exactly one. The only larger strict low scores in the tail run from a hub to one of its two children. -/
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

namespace Seven
open OneY OneY.Numeric Native Blocks
open OneY.Star (B)
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem later (p : 3≤x) (q : x<6) (r : 3≤y) (s : y<6) (f : m<l)
    (v : y+off l<cols n) : chart n 0 (x+off m) (y+off l)=1 := by
  have w := succ_cut (by decide : 3<6) m
  have g : x+off m<3+off (m+1) := by rw [w];exact Nat.add_lt_add_right q _
  rw [read v,previous g r s f, fence_score (fence bad 0 (m+1)) (by omega) g
    (Nat.add_le_add_right r _) (Nat.add_le_add_right s.le _),
    within bad 0 (m+1) le_rfl r s,raised_above _ le_rfl,w,end_seam bad 0 m p q,
    raised_above _ le_rfl]
  rcases (show x=3 ∨ x=4 ∨ x=5 by omega) with rfl|rfl|rfl <;>
    rcases (show y=3 ∨ y=4 ∨ y=5 by omega) with rfl|rfl|rfl <;> rfl

theorem tail (p : 3≤x) (l : x<y) (v : y<cols n) :
    chart n 0 x y=1 ∨ ∃ m, x=3+off m ∧ (y=4+off m ∨ y=5+off m) ∧ chart n 0 x y=2 := by
  obtain ⟨a,i,q,r,rfl⟩ := decompose p
  obtain ⟨b,j,g,s,rfl⟩ := decompose (p.trans l.le)
  have e : a≤b := by change i+a*3<j+b*3 at l;omega
  rcases e.lt_or_eq with e|rfl
  · exact .inl (later q r g s e v)
  have d : i<j := by omega
  rw [same_block q d.le s v]
  rcases (show (i=3 ∧ j=4) ∨ (i=3 ∧ j=5) ∨ (i=4 ∧ j=5) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr ⟨a,rfl,.inl rfl,rfl⟩
  · exact .inr ⟨a,rfl,.inr rfl,rfl⟩
  exact .inl rfl

theorem positive (p : 3≤x) (l : x<y) (v : y<cols n) : 0<chart n 0 x y := by
  rcases tail p l v with f|⟨_,_,_,f⟩ <;> omega

theorem cheap_tail (p : 3≤x) (l : x<y) (v : y<cols n)
    (e : ∀ m, x=3+off m → 5+off m<y) : chart n 0 x y=1 := by
  rcases tail p l v with f|⟨m,r,w,_⟩
  · exact f
  have := e m r
  omega

#print axioms tail
end Seven
end Twin
end GapStudy.GapNext.Leaf
