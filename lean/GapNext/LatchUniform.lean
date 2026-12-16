import GapNext.LatchCenters

/-! Taking the minimum over valid local ranks produces one gauge on the whole finite two-child class. A single witness suffices to establish each inequality. -/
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

noncomputable section
def values (n : ℕ) (D : Scores) : Set O := {α | ∃ G : Gauge, G.domain n D ∧ G.tick n D=α}
def minimum (n : ℕ) (D : Scores) : O := sInf (values n D)

theorem min_le {G : Gauge} (h : G.domain n D) : minimum n D ≤ G.tick n D :=
  csInf_le (s:=values n D) ⟨0,fun _ _ => bot_le⟩ ⟨G,h,rfl⟩

theorem attained (h : Shape n D) : ∃ G : Gauge, G.domain n D ∧ G.tick n D=minimum n D := by
  obtain ⟨G,_,p⟩ := holds h
  exact csInf_mem (s:=values n D) ⟨_,G,p,rfl⟩

theorem min_read (h : Shape n D) (l : Agree n D E) : minimum n E≤minimum n D := by
  obtain ⟨G,p,r⟩ := attained h
  have q := G.transfer p l
  exact (min_le q.1).trans_eq (q.2.trans r)

def allWidths (A : Center β) : Gauge where
  domain := Shape
  tick := minimum
  limit := depth β
  bounded := by
    intro n D h
    obtain ⟨G,e,p⟩ := A.iterative (n+1)
    have q := p (Nat.lt_succ_self _) h
    exact (min_le q).trans_lt ((G.bounded q).trans e)
  trim h _ l := h.trim l
  drops := by
    intro n D h m l
    obtain ⟨G,p,r⟩ := attained h
    exact (min_le (G.trim p l.le)).trans_lt ((G.drops p l).trans_eq r)
  transfer h l := ⟨l.shape h,le_antisymm (min_read h l) (min_read (l.shape h) l.symm)⟩
  prepare := by
    intro u D c k j h f
    have s : Charge D u c k j := ⟨⟨f,h.toCore⟩,h.cheap⟩
    obtain ⟨G,p,r⟩ := attained h
    have g := G.prepare p f
    exact ⟨s.next,(min_le g.1).trans (g.2.trans_eq r)⟩

#print axioms allWidths
end
end Latch
end Twin
end GapStudy.GapNext.Leaf
