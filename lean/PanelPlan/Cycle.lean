import PanelPlan.BaseCopy

namespace GapStudy.Chart
open IBLP IBLP.Shift Encodable ThreeSort.Local Arith Arith.Moves
noncomputable section
variable {X Y Z : Diagram} {k : IBLP.WF030.Block} {a b c h m n i j u v x y z L s t r : ℕ} {F J : ℕ → ℕ}
local notation "A" => genuine


open IBLP.Shift.AtBlock IBLP.Shift.TR Station.Seed

/-! Repeating a block of the expanded seed. Grade one has a
three-point row in place of the first full staircase. -/
local notation "C" => stamp j b
local notation "J0" => WF030.Block.φ (stamp j b) ∘ spineAt

theorem start_below (j b : ℕ) : (stamp j b).P≤TR.slot j := by
  rw [cut]
  cases j with
  | zero => decide
  | succ j =>
    change spineAt (j+3)≤_
    rw [spine_slot];exact (slot_mono _).le

theorem fits (l : i≤j) : TR.slot i+i<(seed j).length := by
  have y := (inc l).length_le
  rw [layer_size,layer_size] at y
  rw [seed_end];have := slot_mono j;omega

theorem complete_layer (l : i≤j) (u : (C).P≤TR.slot i)
    (r0 : Built j ((C).front (TR.slot i)) (J0) (i+2)) :
    Built j ((C).front (TR.slot (i+1))) (J0) (i+3) := by
  have p := shift_close r0 (literal j b) (genuine_out j b) l u (fits l)
    (seed_deck (l.trans (Nat.le_succ _))) (spine_slot i).symm
  rw [TR.slot,←Nat.add_assoc];exact p

theorem first_part
    (r0 : Built j ((C).front (spineAt (j+2))) (J0) (j+1)) :
    Built j ((C).front (TR.slot j)) (J0) (j+2) := by
  cases j with
  | zero =>
    have p := literal 0 b
    have a : (stamp 0 b).P=spineAt 2 := cut _ _
    have e : spineAt 2<(stamp 0 b).X.length := a.symm.trans_lt p.room
    have k : (stamp 0 b).row (spineAt 2)=WF030.three (spineAt 0) (spineAt 1) (spineAt 2) := by
      change IBLP.line (seed 0) 4=WF030.three 2 3 4
      rw [read (m:=0) (i:=0) (by decide) (by decide) (by decide)]
      rfl
    have z := shift_long (j:=0) (F:=spineAt) (k:=stamp 0 b) r0 p (genuine_out 0 b) a.le e k
    rw [show spineAt 2+1=TR.slot 0 by rfl] at z
    exact z
  | succ j =>
    have e : (stamp (j+1) b).P=TR.slot j := (cut _ _).trans (spine_slot j)
    rw [show j.succ+2=j+3 by omega,spine_slot] at r0
    exact complete_layer (b:=b) (Nat.le_succ j) e.le r0

theorem last_part (p : Built j ((C).front (TR.slot (j+1))) (J0) (j+3)) :
    Built j (out (C)) ((C).φ ∘ Station.Seed.right j) (j+1) := by
  have a := literal j b
  have f := genuine_out j b
  have c := (start_below j b).trans (slot_mono _).le
  have v : (C).X.length=TR.slot (j+1)+j+1 := (seed_end j).trans (Nat.add_assoc ..).symm
  have g := shift_open p a f le_rfl c (by rw [v];omega)
    ((seed_deck (m:=j) le_rfl).shorter (Nat.le_succ _))
  have x := a.finish
  rw [WF030.Block.done,v,Nat.add_sub_cancel] at x
  rw [x] at g
  apply g.rename
  rintro (_|i) _
  · exact congrArg _ (spine_slot _)
  rfl

theorem cycle (j b : ℕ) : Built j (expand (seed j) b) (site (seed j) b ∘ Station.Seed.right j)
    (j+1) := by
  induction b with
  | zero =>
    rw [WF030.expand_zero]
    exact initial _
  | succ b ih =>
    exact last_part (complete_layer le_rfl (start_below j b) (first_part (relink ih)))

#print axioms cycle

end
end GapStudy.Chart

