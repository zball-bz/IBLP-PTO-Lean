import PanelPlan.Prefix

namespace GapStudy.Chart
open IBLP IBLP.Shift Encodable ThreeSort.Local Arith Arith.Moves
noncomputable section
variable {X Y Z : Diagram} {k : IBLP.WF030.Block} {a b c h m n i j u v x y z L s t r : ℕ} {F J : ℕ → ℕ}
local notation "A" => genuine


/-! A path of visible marks from a high anchor to the current tip.
Its sequence of slots records the exact cost of a future opening. -/
abbrev table (s : ℕ) := History.diagram (raw A s)
abbrev lengthAt (s : ℕ) := (table s).length+1

theorem address (s : ℕ) : nxt A s=lengthAt s := nxt_std _

structure Rail (s : ℕ) (F : ℕ → ℕ) (L : ℕ) : Prop where
  point : ∀ i, i≤L → Arith.Moves.on A s (F i)
  edge : ∀ i, i<L → Arith.Moves.edge A s (F i) (F (i+1))
  price : ∀ i, i≤L → slot A s (F i)=i
  top : tip A s=F L

structure Built (j : ℕ) (X : Diagram) (F : ℕ → ℕ) (L : ℕ) : Prop where
  found : ∃ h s, Build A (j+1) h (F 0) s ∧ table s=X ∧ Rail s F L

namespace Rail
variable (r0 : Rail s F L)
include r0
theorem physical (l : i<L) (w : Stem A s) : Qedge (table s) (F i) (F (i+1)) := by
  have e := (Ordinary.edge_frame w ..).mp (r0.edge i l)
  exact ⟨e.lt,(Ordinary.frame w).bounded e.right,e.qeq⟩

theorem strict (p : i<j) (l : j≤L) : F i<F j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have b := (lt_std ..).mp (r0.edge j l).lt
    rcases (Nat.le_of_lt_succ p).eq_or_lt with rfl|x
    · exact b
    exact (ih x (by omega)).trans b

theorem short (w : Stem A s) (l : i≤L) : F i<lengthAt s := by
  have e := w.below (r0.point _ l)
  rwa [lt_std,address] at e

theorem relabel (e : ∀ i, i≤L → F i=J i) : Rail s J L := by
  refine ⟨?_,?_,?_,r0.top.trans (e L le_rfl)⟩
  · intro i l;rw [←e _ l];exact r0.point i l
  · intro i l;rw [←e _ l.le,←e _ l];exact r0.edge i l
  intro i l;rw [←e _ l];exact r0.price i l

theorem push (w : Live A s) (p : Tack A s t) (e : lengthAt s=F (L+1))
    (n : slot A t (nxt A s)=L+1) : Rail t F (L+1) := by
  have u := w.1.stem
  have h : nxt A s=F (L+1) := (address _).trans e
  refine ⟨?_,?_,?_,p.endAt.trans h⟩
  · intro i l
    rcases l.eq_or_lt with rfl|l
    · rw [←h];exact p.last.right
    exact p.inOld u (r0.point _ (Nat.le_of_lt_succ l))
  · intro i l
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|l
    · rw [←h,←r0.top];exact p.last
    exact p.keep u (r0.edge _ l)
  intro i l
  rcases l.eq_or_lt with rfl|l
  · rw [←h];exact n
  have b := r0.point _ (Nat.le_of_lt_succ l)
  exact ((p.node u b).slot b).symm.trans (r0.price _ (Nat.le_of_lt_succ l))

end Rail
#print axioms Rail.push

end
end GapStudy.Chart
