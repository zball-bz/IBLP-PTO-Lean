import PanelPlan.Open

namespace GapStudy.Chart
open IBLP IBLP.Shift Encodable ThreeSort.Local Arith Arith.Moves
noncomputable section
variable {X Y Z : Diagram} {k : IBLP.WF030.Block} {a b c h m n i j u v x y z L s t r : ℕ} {F J : ℕ → ℕ}
local notation "A" => genuine


/-! All marks on the opened staircase are real consecutive slot
numbers. The potentially nonconsecutive old physical addresses
are replaced by the addresses of the new family members. -/
namespace Partial
variable (w : Partial s X m F)
local notation "D" => promoted A s 0
local notation "R" => preRow A s (encode X)
local notation "T" => opening A s (encode X)
local notation "J0" => opposite (tip A s) (lengthAt s)
include w

theorem index (l : i≤m) :
    Live A (T i) ∧ Work A (T i) (R i) ∧ Silent A (T i) (T (i+1)) := by
  have q := w.open_rows.index ((le_std ..).mpr l)
  erw [add_std] at q
  exact q

theorem charged (l : i≤m) : slot A (T (i+1)) (nxt A (T i))=i+1 := by
  have a := w.index l
  have y := w.open_rows.pivot_cost ((le_std ..).mpr l)
  erw [add_std] at y
  have e : T (i+1)=shortStep A (T i) (R i) := by
    have b := chain_step w.rows.live.2.2.canonical (encode X) i
    erw [add_std] at b
    exact b
  erw [e,(a.2.1.writes a.1).slot_eq];exact y

theorem slot_address (i : ℕ) : lengthAt (T i)=lengthAt s+i := by
  have e := chain_at w.rows.live.2.2.canonical (encode X) i
  erw [add_std,nxt_std,nxt_std] at e
  change lengthAt (T i)=lengthAt D+i at e
  unfold lengthAt table at e ⊢
  erw [(promoted_data w.live.1.stem 0).rows] at e
  exact e

theorem marked (l : i≤m+1) : Rail (T i) J0 i := by
  induction i with
  | zero =>
    have a : T 0=D := chain_zero A D (encode X)
    rw [a]
    have b := w.anchor.restart w.change
    refine ⟨?_,fun i l => (Nat.not_lt_zero _ l).elim,?_,(promoted_data w.live.1.stem 0).tip⟩
    · rintro i l;obtain rfl := Nat.eq_zero_of_le_zero l;exact b.marked
    intro i l;obtain rfl := Nat.eq_zero_of_le_zero l;exact b.zero
  | succ i ih =>
    have k := Nat.le_of_succ_le_succ l
    have q := w.index k
    exact (ih (by omega)).push q.1 q.2.2.tack (w.slot_address _) (w.charged k)

theorem built {p : ℕ} (q : Build A (j+1) p (F 0) s) (l : m≤j) :
    Built j X J0 (m+1) := by
  have f := w.open_rows
  have a := q.openRows m (Nat.succ_le_succ l) (by rw [number_std];exact f)
  have h := f.final_table
  erw [number_std,add_std] at a
  erw [add_std] at h
  exact ⟨_,_,a,by unfold table;erw [h,History.diagram_encode],w.marked le_rfl⟩

#print axioms built
end Partial

end
end GapStudy.Chart
