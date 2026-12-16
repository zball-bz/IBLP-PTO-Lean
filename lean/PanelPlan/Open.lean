import PanelPlan.Work

namespace GapStudy.Chart
open IBLP IBLP.Shift Encodable ThreeSort.Local Arith Arith.Moves
noncomputable section
variable {X Y Z : Diagram} {k : IBLP.WF030.Block} {a b c h m n i j u v x y z L s t r : ℕ} {F J : ℕ → ℕ}
local notation "A" => genuine


/-! The unsealed final part changes the base of the rising slots
exactly once. Every centre used here is strictly before the old tip. -/

structure Partial (s : ℕ) (X : Diagram) (m : ℕ) (F : ℕ → ℕ) : Prop where
  part : Part s X m F
  path : Rail s F (m+3)
  anchor : Anchor A s (F 0)

namespace Partial
variable (w : Partial s X m F)
local notation "D" => promoted A s 0
local notation "R" => preRow A s (encode X)
include w

theorem live : Live A s := w.part.live
theorem change : slot A s (tip A s)≠0 := by
  erw [w.path.top,w.path.price _ le_rfl]
  exact Nat.succ_ne_zero _
theorem point (l : i≤m+2) : Arith.Moves.on A s (F i) := w.path.point _ (by omega)
theorem low (l : i≤m+2) : @LT.lt (A).N (numLt A) (F i) (tip A s) := by
  erw [lt_std,w.path.top]
  exact w.path.strict (by omega) le_rfl

theorem now : Anchor A D (tip A D) := by
  have h := w.anchor.restart w.change
  erw [(promoted_data w.live.1.stem 0).tip]
  exact h

theorem rows : Part D X m F :=
  let k := promoted_data w.live.1.stem 0
  w.part.same w.now.live k.rows k.tip

theorem link (l : i≤m+1) : edge A D (F i) (F (i+1)) := by
  apply (promoted_prune w.live.1.stem (o:=0) (.inl w.change)).common.edges
    (w.path.edge _ (by omega))
  erw [(promoted_data w.live.1.stem 0).tip]
  exact (le_std ..).mpr (Nat.le_of_lt ((lt_std ..).mp (w.low (Nat.succ_le_succ l))))

theorem pay (l : i≤m+2) : slot A D (F i)=i := by
  have h := (promoted_data w.live.1.stem 0).early _ (w.low l)
  exact (h.slot (w.point l)).symm.trans (w.path.price _ (by omega))

theorem work : Work A D (R 0) := by
  have p := promoted_data w.live.1.stem 0
  exact w.rows.work (w.pay (by omega)) (w.pay (by omega)) (w.link (by omega))
    (w.link (by omega)) w.now (mt ((p.early _ (w.low (by omega : 0≤m+2))).start
      (w.point (by omega))).mpr w.anchor.closed)
    (promoted_shut w.live.1.stem w.change (old_shut w.anchor))

theorem blue (l : i≤m) : slot A D (center A (R i))≠0 := by
  erw [preRow,(w.rows.eq l).2.1,w.pay _]
  · exact Nat.succ_ne_zero _
  omega

theorem step (l : i≤m) : edge A D (pivot A (R i)) (center A (R i)) := by
  erw [preRow,(w.rows.eq l).1,(w.rows.eq l).2.1]
  exact w.link (Nat.succ_le_succ l)

theorem flight : BlueFlight A D (encode X) m := by
  refine ⟨by erw [add_std];exact w.rows.scene,w.now.live,w.work,?_,?_,?_,?_⟩
  · intro i h
    erw [lt_std] at h
    erw [add_std,add_std]
    exact (w.rows.neighbor h).1
  · intro i h;exact w.step ((le_std ..).mp h)
  · intro i h;exact w.blue ((lt_std ..).mp h).le
  intro i h f
  have g := ((lt_std ..).mp h).le
  exact w.blue g (w.now.live.1.stem.begins _ (w.step g).right f)

theorem open_rows : OpenRows A s (F 0) m (encode X) := by
  refine ⟨w.anchor,w.change,w.flight,?_,?_,?_,?_,?_⟩
  · erw [size_std,History.diagram_encode,add_std,add_std,size_std]
    exact w.part.whole.symm
  · intro i h;exact (w.rows.eq ((le_std ..).mp h)).2.2
  · intro i h
    erw [le_std] at h
    erw [preRow,(w.rows.eq h).1,lt_std]
    exact w.path.strict (i:=0) (j:=Nat.succ i) (Nat.zero_lt_succ i) ((Nat.succ_le_succ h).trans (show m+1≤m+3 by omega))
  · intro i h
    erw [le_std] at h
    erw [preRow,(w.rows.eq h).2.1]
    exact w.low (Nat.add_le_add_right h 2)
  intro i h
  erw [le_std] at h
  erw [preRow,(w.rows.eq h).1,add_std]
  exact w.path.price _ (by have := Nat.succ_le_succ h;exact this.trans (by omega))

#print axioms open_rows
end Partial

end
end GapStudy.Chart
