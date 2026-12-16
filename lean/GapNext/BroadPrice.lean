import GapNext.BroadPocket

/-! Use the inner clock on every unmarked interval. Only the children that themselves witness an exception need its full limit as a provisional price. -/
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

namespace Broad
open Latch

noncomputable section
open Classical
namespace Clock
variable {M : Clock}

structure Fits (M : Clock) (n : ℕ) (D : Scores) : Prop where
  d : Soft n D
  read : ∀ {z}, Second n D z → M.inside n D z

def price (M : Clock) (n : ℕ) (D : Scores) (z : ℕ) : O :=
  if Marked n D z then M.limit else M.localTick n D z

theorem base_price (g : ¬Marked n D z) : M.price n D z=M.localTick n D z := if_neg g
theorem whole (g : Marked n D z) : M.price n D z=M.limit := if_pos g

theorem bound (g : M.inside n D z) : M.price n D z ≤ M.limit := by
  unfold price
  split
  · exact le_rfl
  exact (M.bounded g).le

theorem Fits.trim (g : M.Fits n D) (q : m≤n) : M.Fits m D := by
  refine ⟨g.d.trim q,?_⟩
  intro z s
  exact M.trim (g.read (second_mono s q)) (g.d.d.trim_width s.last q)

theorem Fits.transfer (g : M.Fits n D) (l : Agree n D E) : M.Fits n E := by
  refine ⟨g.d.read l,?_⟩
  intro z s
  have f := s.last
  have a := le_antisymm (l.width_le g.d.d f) (Agree.width_le l.symm (l.core g.d.d) f)
  unfold inside
  rw [←a]
  exact (M.transfer (g.read (Agree.second l.symm s)) (l.slice (width_bound f D))).1

theorem cut_price (g : M.Fits n D) (q : m≤n) (s : Second m D z) :
    M.price m D z≤M.price n D z := by
  by_cases e : Marked n D z
  · exact (bound ((g.trim q).read s)).trans_eq (whole e).symm
  have t : ¬Marked m D z := by rintro ⟨_,_,s⟩;exact e ⟨_,_,s.trim q⟩
  rw [base_price e,base_price t]
  exact (M.restrict (g.read (second_mono s q)) (g.d.d.trim_width s.last q) (Agree.refl _ _)).2

theorem read_price (g : M.Fits n D) (l : Agree n D E) (s : Second n D z) :
    M.price n E z=M.price n D z := by
  by_cases e : Marked n D z
  · obtain ⟨_,_,h⟩ := e
    rw [whole (show Marked n E z from ⟨_,_,h.read l⟩),whole (show Marked n D z from ⟨_,_,h⟩)]
  have t : ¬Marked n E z := by rintro ⟨_,_,s⟩;exact e ⟨_,_,s.read l.symm⟩
  have f := s.last
  have a := le_antisymm (l.width_le g.d.d f) (Agree.width_le l.symm (l.core g.d.d) f)
  rw [base_price e,base_price t,localTick,localTick,←a]
  exact (M.transfer (g.read s) (l.slice (width_bound f D))).2

#print axioms read_price
end Clock
end
end Broad
end Twin
end GapStudy.GapNext.Leaf
