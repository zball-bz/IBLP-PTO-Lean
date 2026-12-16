import PanelRoot.Platform

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

theorem platform_start (A : World) : start A (platform A) 0 ∧ slot A (platform A) 1=1 := by
  have k := first_three A 1
  have a := blank_live A 1
  have r := (blank_read A 1).2.2.2.2
  have z := (empty_pair A 1).silent.tack.node a.1.stem r.marked
  have u : start A (initialOne A) 0 := (z.start r.marked).mp (r.start.mpr (pos_one A).ne')
  have l := k.live.1.stem
  have x : slot A (initialOne A) 1=1 := by
    exact (congrArg (slot A (initialOne A)) (first_gap A).2.1).symm.trans k.slot
  have b : on A (initialOne A) 1 := by
    rw [←(first_gap A).2.1];exact l.top
  have g := k.silent.tack
  obtain ⟨v,_,e,_⟩ := first_blue A
  have q := promoted_data v.1.stem 0
  have m := (lt_succ.mpr (le_refl (1:A.N))).trans_eq e.symm
  have y := (g.node l k.edge.left).trans (q.early _ ((pos_one A).trans m))
  have w := (g.node l b).trans (q.early _ m)
  exact ⟨(y.start k.edge.left).mp u,(w.slot b).symm.trans x⟩

theorem initial_seat (A : World) : ASeat A (platform A) 0 1 0 (firstThree A) := by
  obtain ⟨v,p,q,l,r⟩ := platform_shape A
  have e := promoted_data (first_blue A).1.1.stem 0
  have y := platform_start A
  have h : slot A (platform A) (tip A (platform A))=0 := by
    rw [platform,e.tip];exact e.endAt.slot
  have n : ¬hot A (platform A) (tip A (platform A)) := by
    rw [platform,e.tip];exact fun z => e.endAt.hot.mp z rfl
  have f : ¬start A (platform A) 1 := fun i =>
    (pos_one A).ne' (y.2.symm.trans (v.1.stem.begins _ l.right i))
  have g : ¬start A (platform A) (tip A (platform A)) := by
    rw [platform,e.tip];exact fun z => e.endAt.start.mp z rfl
  exact ⟨foundation A _ v q p l r,v,h,n,y.1,y.2,(shut.single v.1.stem l f).join
    (shut.single v.1.stem r g)⟩

#print axioms initial_seat

end
end GapStudy.ThreeSort.Local.Arith.Moves
