import GapNext.LatchMoved

/-! A second child without a blocked endpoint among its descendants uses exactly the earlier two-child rank. When this child pays the bottom row, it cannot have a blocked endpoint. -/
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

namespace Latch

def Clear (n : ℕ) (D : Scores) (z : ℕ) :=
  ∀ {i x p}, Hazard n D i x p → z<x → 0<D 0 z x → False

theorem Clear.trim (s : Clear n D z) (l : m≤n) : Clear m D z := fun h => s (h.trim l)
theorem Clear.read (s : Clear n D z) (w : Agree n D E) : Clear n E z :=
  fun e p q => s (e.read w.symm) p (q.trans_eq (w (by decide) p.le e.last).symm)

theorem Clear.cheap (g : Clear n D z) (s : Second n D z) : Cheap n D z :=
  fun f v h _ a => le_of_not_gt fun b => g ⟨s,f,v,h,a,b⟩ f h

theorem Clear.shape (g : Clear n D z) (d : Core n D) (l : z<n) :
    Shape (width n D z) (slice D z) := by
  let v : View n D (z+1) (width n D z) (slice D z) := ⟨width_bound l D,fun _ _ _ => rfl⟩
  refine ⟨v.core d,?_⟩
  intro t s x p q r i m
  apply le_of_not_gt
  intro h
  have w : Hazard n D (z+1+t) (z+1+x) (z+1+i) :=
    ⟨v.second s,Nat.add_lt_add_left p _,v.at_col q,r,Nat.add_le_add_left m _,h⟩
  exact g w (by omega) (d.descendant l (by omega) (by omega))

namespace Step
variable (H : Step D u c k j)
include H

theorem clear_payer (s : Second (u+1) D c) : Clear (u+1) D c := by
  intro i x p e q v
  have b := H.chart.rule e
  rcases (Nat.le_of_lt_succ e.last).lt_or_eq with h|rfl
  · exact H.live.ne' (b.protect rfl s q v h H.un)
  obtain ⟨_,_,t⟩ := s
  obtain ⟨rfl,rfl⟩ := H.child t.last
  have := H.bottom rfl rfl
  have := b.hi
  omega

theorem earlier_clear (s : Second (u+1) D z) (g : Clear (u+1) D z) (m : z<u) :
    Clear (u+(u-c)+1) (D.copy c u k j) z := by
  intro i x p e q v
  rcases H.original e with ⟨f,h⟩|⟨i,y,a,rfl,rfl,rfl,h⟩
  · rw [Scores.copy,Score.copy_internal f] at v
    exact g h q v
  rcases lt_or_ge y c with r|r
  · rw [old_of_lt r] at q v
    rw [Scores.copy,Score.copy_internal (r.trans H.lt)] at v
    exact g h q v
  rcases lt_or_ge z c with b|b
  · rw [←old_of_lt (u:=u) b,H.old_live (b.le.trans r)] at v
    exact g h (b.trans_le r) v
  exact g (H.cross s b m r h.last v) m (H.across m r h.last v)

theorem old_clear (g : Clear (u+1) D z) :
    Clear (u+(u-c)+1) (D.copy c u k j) (old c u z) := by
  intro i x p e q v
  rcases H.original e with ⟨f,h⟩|⟨i,y,a,rfl,rfl,rfl,h⟩
  · have r : z<c := by by_contra t;rw [old_of_ge (not_lt.mp t)] at q;omega
    rw [old_of_lt r] at q v
    rw [Scores.copy,Score.copy_internal f] at v
    exact g h q v
  have l := (monotone c u).lt_iff_lt.mp q
  exact g h l ((H.old_live l.le).mp v)

#print axioms clear_payer
end Step
end Latch
end Twin
end GapStudy.GapNext.Leaf
