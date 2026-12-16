import GapNext.IsleUniform

/-! The first nonzero point of a six-column strict-root order contains cofinally many smaller centers. Each distance increase can be absorbed below this same point. -/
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

open GapStudy.GapNext.Dynamic (original initial_lt initial_edge)

theorem center_of {x y z w p : Point (s+1)}
    (h : x<y) (v : y<z) (l : z<w) (e : Edge x y z) (f : Edge p x w) (a : p<x) :
    Center x := by
  refine ⟨(show 0≤depth p from bot_le).trans_lt (Dynamic.depth_lt a),?_⟩
  intro α t
  obtain ⟨b,q⟩ := typein_surj (α:=Point (s+1)) (· < ·) (t.trans (typein_lt_type _ _))
  have bx := (typein_lt_typein (α:=Point (s+1)) (· < ·)).mp (q.trans_lt t)
  obtain ⟨i,j,k,m,r,s,u,d⟩ := Dynamic.reflect h v l e f bx
  exact ⟨_,_,_,_,q.symm,m,r,s,u,d⟩

theorem below {a : Point 6} (h : a<first) : ∃ b : Point 6, a<b ∧ b<first ∧ Center b := by
  classical
  let p : Point 6 := original 0 (by decide)
  let y : Point 6 := original 2 (by decide)
  let z : Point 6 := original 3 (by decide)
  let w : Point 6 := original 4 (by decide)
  let v : Point 6 := original 5 (by decide)
  have e : p<first := initial_lt _ _ (by decide) _
  have f : first<y := initial_lt _ _ (by decide) _
  have g : y<z := initial_lt _ _ (by decide) _
  have l : z<w := initial_lt _ _ (by decide) _
  have t : w<v := initial_lt _ _ (by decide) _
  let A : Finset (Point 6) := {p,a,first,y,z,w}
  have low : ∀ x∈A, x<v := by
    intro x m
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact e.trans (f.trans (g.trans (l.trans t)))
    · exact h.trans (f.trans (g.trans (l.trans t)))
    · exact f.trans (g.trans (l.trans t))
    · exact g.trans (l.trans t)
    · exact l.trans t
    exact t
  obtain ⟨B⟩ := Dynamic.partial_exists (A:=A) (x:=first) (by simp [A]) low
    (show Edge p first v from initial_edge _ _ _ (by decide) (by decide) _)
  have m0 : p∈A := by simp [A]
  have m1 : first∈A := by simp [A]
  have m2 : y∈A := by simp [A]
  have m3 : z∈A := by simp [A]
  have m4 : w∈A := by simp [A]
  have m : a∈A := by simp [A]
  exact ⟨B.map first,(B.fixed m h).symm.trans_lt (B.inc m m1 h),B.below m1,
    center_of (B.inc m1 m2 f) (B.inc m2 m3 g) (B.inc m3 m4 l)
      (B.keep m1 m2 m3 (initial_edge _ _ _ (by decide) (by decide) _))
      (B.keep m0 m1 m4 (initial_edge _ _ _ (by decide) (by decide) _))
      (B.inc m0 m1 e)⟩

theorem any_distance (δ : ℕ) :
    ∃ M : Broad.Clock, M.limit<depth first ∧ Covers δ M := by
  induction δ with
  | zero =>
    obtain ⟨b,_,m,A⟩ := below (show (original 0 (by decide) : Point 6)<first from
      initial_lt _ _ (by decide) _)
    obtain ⟨P,t,c⟩ := zero A
    exact ⟨_,t.trans_lt (Dynamic.depth_lt m),c⟩
  | succ δ ih =>
    obtain ⟨G,l,p⟩ := ih
    obtain ⟨a,f⟩ := typein_surj (α:=Point 6) (· < ·) (l.trans (typein_lt_type _ _))
    have q := (typein_lt_typein (α:=Point 6) (· < ·)).mp (f.trans_lt l)
    obtain ⟨b,h,m,A⟩ := below q
    obtain ⟨P,t,c⟩ := grow A p (f.symm.trans_lt (Dynamic.depth_lt h))
    exact ⟨_,t.trans_lt (Dynamic.depth_lt m),c⟩

#print axioms any_distance
end Isle
end Twin
end GapStudy.GapNext.Leaf
