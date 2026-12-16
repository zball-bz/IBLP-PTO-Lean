import GapNext.LeafEdges

/-! Reflection of the paying finite support realizes one actual two-band preparation. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


open GapStudy.GapNext.Dynamic (Point Edge depth)
variable {s : ℕ} {β γ τ : Point (s+1)}
noncomputable section

namespace Mark
variable (A : Mark n D β τ) (h : Pay D n c u k j) (f : A.Return c u k j)

include h
theorem new_low (f : A.Return c u k j) (l : x < y) (q : y < fresh n c u)
    (t : 0 < i) (r : i ≤ D.copy c u k j 0 x y) :
    Edge (price β ((A.b.update h).tag x i)) (A.move f x) (A.move f y) := by
  change Edge (price β (A.b.nextTag c u k x i)) _ _
  unfold Scores.copy at r
  rcases Neighbour.rect l.le h.cu h.un q with e|⟨v,w,rfl,rfl,b,z⟩|⟨w,rfl,b,m,d,a⟩
  · rw [Score.copy_internal e] at r
    rw [Bank.nextTag,if_pos (l.trans e),move,move,if_pos (l.trans e),if_pos e]
    exact A.inner_low h f l e t r
  · rw [Score.copy_old h.cu b] at r
    rw [A.move_old h,A.move_old h,A.b.tag_old h]
    exact A.old_low h ((monotone c u).lt_iff_lt.mp l) z t r
  rw [Score.copy_cross h.cu b m d] at r
  rw [A.move_old h,move,if_pos m,Bank.nextTag,if_pos m]
  exact A.seam_low h f b m d a t r

theorem new_inc (f : A.Return c u k j) (l : x < y) (q : y < fresh n c u) :
    A.move f x < A.move f y := by
  rcases Neighbour.rect l.le h.cu h.un q with e|⟨v,w,rfl,rfl,b,z⟩|⟨w,rfl,b,m,d,a⟩
  · rw [move,move,if_pos (l.trans e),if_pos e]
    exact f.inc (A.in_scope (l.trans e)) (A.in_scope e) (A.inc l (e.trans h.un))
  · rw [A.move_old h,A.move_old h]
    exact A.inc ((monotone c u).lt_iff_lt.mp l) z
  rw [A.move_old h,move,if_pos m]
  rcases d.lt_or_eq with d|rfl
  · exact (f.below (A.in_scope m)).trans (A.inc d a)
  exact f.below (A.in_scope m)

def update (f : A.Return c u k j) : Mark (fresh n c u) (D.copy c u k j) β τ where
  d := h.next
  b := A.b.update h
  role := A.move f
  above := by
    intro i l
    rcases Bank.range_cases h l with e|⟨x,rfl,v⟩
    · rw [move,if_pos e]
      have z := f.inc A.hub (A.in_scope e) (A.above (e.trans h.un))
      rwa [A.fix_fee h f (Finset.mem_insert_self _ _)] at z
    rw [A.move_old h]
    exact A.above v
  below := by
    intro i l
    rcases Bank.range_cases h l with e|⟨x,rfl,v⟩
    · rw [move,if_pos e]
      exact (f.below (A.in_scope e)).trans (A.below (h.cu.trans h.un))
    rw [A.move_old h]
    exact A.below v
  inc := A.new_inc h f
  low := A.new_low h f
  high := A.new_high h f

omit h
theorem prepared {e : ℕ → ℕ} (w : Scores.Prepare 2 n D m E e) :
    Nonempty (Mark n D β τ) → Nonempty (Mark m E β τ) := by
  induction w with
  | refl => exact id
  | step _ a b l q ih =>
    intro t
    obtain ⟨A⟩ := ih t
    let h : Pay _ _ _ _ _ _ := ⟨A.d,a,b,l,q⟩
    obtain ⟨f⟩ := A.reflect h
    exact ⟨A.update h f⟩

theorem round (w : Scores.Round 2 n D m E) :
    Nonempty (Mark n D β τ) → ∃ γ < τ, Nonempty (Mark m E β γ) := by
  rintro t
  obtain ⟨l,F,e,h,v,rfl⟩ := w
  obtain ⟨B⟩ := prepared h t
  exact ⟨_,B.below v,⟨B.drop v⟩⟩

#print axioms round
end Mark
end
end GapStudy.GapNext.Leaf

