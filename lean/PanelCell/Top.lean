import PanelCell.Twins

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
namespace Scan
variable (d : Scan A s r k t)
include d

theorem steps (l : j≤countNew A k s) :
    pivot A (rowAt A k (nxt A s) j)=part A k s t (center A r) j ∧
    center A (rowAt A k (nxt A s) j)=part A k s t (center A r) (j+1) :=
  let a := (column_data _ _ _ _ _ _ d l).2.2
  ⟨a.1,a.2.1⟩

theorem fixed (l : j≤countNew A k s) :
    minPt A (rowAt A k (nxt A s) j)=φ A k (minPt A r) ∧
    head A (rowAt A k (nxt A s) j)=φ A k (head A r) :=
  (column_data _ _ _ _ _ _ d l).2.2.2.2

theorem piv : pivot A (baseRow A k s)=φ A k (pivot A r) := by
  rw [baseRow,(d.steps (zero_bound _ _)).1,part,at_zero,d.work.central.qeq]
theorem cen : center A (baseRow A k s)=part A k s t (center A r) 1 := by
  rw [baseRow,(d.steps (zero_bound _ _)).2,zero_add]

theorem top : Work A t (baseRow A k s) := by
  have f := d.work
  have a := d.got.icon f.first
  have h := d.got.icon f.imageHead
  have b := d.got.src.1.stem
  have m := d.fixed (zero_bound A (countNew A k s))
  change minPt A (baseRow A k s)=_ ∧ head A (baseRow A k s)=_ at m
  refine ⟨d.first_form,?_,?_,d.endAt,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y z c
    obtain ⟨u,v,w,i,r,l,rfl,rfl,rfl⟩ := d.decode c
    have e := f.arrows _ _ _ r
    exact (d.got.arc e.right ((zero_bound _ _).trans_lt e.lt)).step l
  · rw [d.piv,d.cen,part,(cell_pad _ _ _ _ _ d).1.symm,f.central.qeq]
    exact d.arc.head
  · rw [m.1,a.slot,f.zero]
  · rw [m.1,d.piv]
    exact d.got.quiet f.first f.cut f.form.lt.le f.shutL
  · rw [m.2]
    exact (d.got.quiet f.imageHead b.top (b.max _ f.imageHead) f.shutR).join d.got.lastShut
  · rw [m.1,m.2,a.start]
    exact fun o => d.got.quiet f.first f.imageHead (f.form.lt.trans f.form.far).le (f.bridge o)
  · intro h
    have y := d.got.tipHot.mp h
    rw [d.piv,d.got.tipRho y,f.dest y]
  · intro x y z c
    obtain ⟨u,v,w,i,r,l,rfl,rfl,rfl⟩ := d.decode c
    exact d.twins r l
  intro x y z c p
  obtain ⟨u,v,w,i,r,l,rfl,rfl,rfl⟩ := d.decode c
  exact d.hot r l p

theorem slot_eq :
    slot A t (pivot A (baseRow A k s))=slot A s (pivot A r) := by
  rw [d.piv,(d.got.icon d.work.cut).slot]

theorem center_edge (l : j≤countNew A k s) :
    edge A t (pivot A (rowAt A k (nxt A s) j)) (center A (rowAt A k (nxt A s) j)) := by
  rw [(d.steps l).1,(d.steps l).2]
  exact (d.got.arc d.work.central.right ((zero_bound _ _).trans_lt d.work.central.lt)).step
    (l.trans_eq d.size)

#print axioms top
#print axioms center_edge
end Scan

end
end GapStudy.ThreeSort.Local.Arith.Moves
