import GapNext.IsleOpen

/-! At a terminal payment the newly exposed interval has the promised bounded width. Previously open intervals carry their local ranks under both copies. -/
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

namespace Isle
open Latch (Hazard Bottom Center minimum allWidths first second)
open Broad (Clock compile Marked)
variable {δ : ℕ}
namespace Payment
variable {M : Broad.Clock} (H : Step δ D u c k j false) (g : Fits δ M (u+1) D) (short : Short δ M)
include H g

theorem prior (s : Second (u+1) D z) (e : z<c) :
    M.inside (u+(u-c)+1) (D.copy c u k j) z ∧
    M.localTick (u+(u-c)+1) (D.copy c u k j) z≤M.localTick (u+1) D z := by
  have t := H.lt
  unfold Broad.Clock.inside Broad.Clock.localTick
  have b := g.read s
  unfold Broad.Clock.inside at b
  rcases Nat.eq_zero_or_pos (D 0 z u) with r|r
  · rw [H.outside_width e r]
    exact M.restrict b le_rfl (H.outside_cells e r)
  rw [H.local_width e r,inside_last (e.trans t).le r]
  rw [inside_last (e.trans t).le r] at b
  let i := c-(z+1)
  let v := u-(z+1)
  have p : z+1+i=c := by unfold i;omega
  have q : z+1+v=u := by unfold v;omega
  have h : Fire D (z+1+v) (z+1+i) k j := by rw [p,q];exact H.toFire
  have w := slice_fire h
  have l : u-z=v+1 := by omega
  have f : Bottom (slice D z) v k j := by
    intro a b
    rw [slice,q]
    exact H.bottom a b
  rw [l] at b
  rw [l,show u+(u-c)-z=v+(v-i)+1 by omega,←q,←p,slice_copy]
  exact M.prepare b w f

include short
theorem exposed (s : Second (u+1) D z) (l : z<u) :
    M.inside (u+(u-c)+1) (D.copy c u k j) z ∧
    M.price (u+(u-c)+1) (D.copy c u k j) z ≤ M.price (u+1) D z := by
  by_cases e : Marked (u+1) D z
  · have f := short (left_bound H e) (sub H.next (by omega))
    exact ⟨f,(Broad.Clock.bound f).trans_eq (Broad.Clock.whole e).symm⟩
  rw [Broad.Clock.base_price e,Broad.Clock.base_price (left_clear H e l)]
  rcases lt_or_ge z c with b|b
  · exact prior H g s b
  have w : Cheap (u+1) D z := Broad.plain s e
  exact M.restrict (g.read s) (H.left_width s w b l) (H.left_cells s w b l)

theorem shifted (s : Second (u+1) D z) :
    M.inside (u+(u-c)+1) (D.copy c u k j) (old c u z) ∧
    M.price (u+(u-c)+1) (D.copy c u k j) (old c u z) ≤ M.price (u+1) D z := by
  have v : old c u z<u+(u-c)+1 := by have := s.last;unfold old;split <;> omega
  by_cases e : Marked (u+1) D z
  · have f := short ((right_one H e).trans (Nat.succ_le_succ (Nat.zero_le _))) (sub H.next v)
    exact ⟨f,(Broad.Clock.bound f).trans_eq (Broad.Clock.whole e).symm⟩
  rw [Broad.Clock.base_price e,Broad.Clock.base_price (right_clear H e)]
  rcases lt_or_ge z c with b|b
  · rw [old_of_lt b]
    exact prior H g s b
  unfold Broad.Clock.inside Broad.Clock.localTick
  rw [H.right_width s b]
  exact M.restrict (g.read s) le_rfl (H.right_cells s (Broad.plain s e) b)

omit short in
theorem strict (s : Second (u+1) D c) :
    M.price (u+(u-c)+1) (D.copy c u k j) c < M.price (u+1) D c := by
  have e := payer_clear H
  rw [Broad.Clock.base_price e,Broad.Clock.base_price (left_clear H e H.lt)]
  have q : Cheap (u+1) D c := Broad.plain s e
  have p := H.left_end s q le_rfl H.lt
  have f : width (u+(u-c)+1) (D.copy c u k j) c<width (u+1) D c := by
    rw [inside_last H.lt.le H.live];omega
  exact (M.transfer (M.trim (g.read s) f.le) (H.left_cells s q le_rfl H.lt)).2.trans_lt
    (M.drops (g.read s) f)

theorem prepared :
    Fits δ M (u+(u-c)+1) (D.copy c u k j) ∧ Update M.price D u c k j := by
  refine ⟨⟨H.next,?_⟩,fun s l => (exposed H g short s l).2,fun s => (shifted H g short s).2,
    fun s => strict H g s⟩
  intro z s
  rcases H.second_source s with ⟨l,p⟩|⟨w,rfl,p⟩
  · exact (exposed H g short p l).1
  exact (shifted H g short p).1

#print axioms prepared
end Payment

end Isle
end Twin
end GapStudy.GapNext.Leaf
