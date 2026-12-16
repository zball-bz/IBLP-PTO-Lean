import YNext.LeafTransfer

namespace GapStudy.ThreeSort.Local.Arith.Moves.Siblings
open OneY.PairPTO.ACA
noncomputable section
variable {A : World} {s t u w x y z i j k a p b r l n m : A.N} {d : ℕ}

/-! The new control has one moved point. Its image is the preceding
long endpoint. On a cold route the entire previous block is already
a legal supply, even though it may still contain hidden siblings. -/
namespace Plant
variable (v : Plant (d+1) A s i)
local notation "T" => cluster d A s i
local notation "C" => control d A s i
include v

theorem duet (y : ¬start A s i) : Duet A T C := by
  have e := v.1.edge
  have m := tack v.1 d
  have r := m.keep v.1.live.1.stem e
  have z := written v.1.live i d
  have h := (silent v.previous).ready.1.stem
  have c := control_low d A s i
  have q := control_last v.1 d
  have a := (m.node v.1.live.1.stem e.right).slot e.right
  have b := (m.node v.1.live.1.stem e.left).slot e.left
  have l : slot A T (tip A s)=1 := a.symm.trans v.1.slot
  have l₀ : slot A T i=0 :=
    b.symm.trans (by
      have h := (threeWay v.1.edge v.1.slot v.1.cold).slots v.1.live.1
      rwa [(three_read ..).2.2.1] at h)
  have t : ¬start A T i := mt ((m.node v.1.live.1.stem e.left).start e.left).mpr y
  have f : ¬start A T (tip A s) := fun g => (pos_one A).ne' (l.symm.trans (h.begins _ r.right g))
  have o : ¬start A T (nxt A s) := fun g => z.start.mp g rfl
  have top := added_cold v.1 d
  rw [Duet_iff,c.2.1,c.2.2.1,q,r.qeq,q,z.endAt]
  refine ⟨c.1,?_,r.right,r.left,r.lt,l₀,?_,shut.single h r f,(r.lt.trans m.last.lt).le,
    fun _ _ h e => (h.not_ge e).elim,fun _ => (shut.single h r f).join (shut.single h m.last o),
    rfl,?_,?_,?_⟩
  · rw [z.rows]
    exact v.2
  · intro j p b l
    rw [c.2.2.1] at b
    rw [c.2.1] at l
    have b₀ := le_antisymm (h.tight _ _ _ r p l) b
    subst j
    exact c.2.2.2.2 c.2.2.1.le (r.lt.trans_eq c.2.1.symm)
  · rw [z.endAt] at top
    exact fun p => (top p).elim
  · intro j p b l
    have u := le_antisymm (h.tight _ _ _ r p l) b
    subst j
    rw [q]
    exact ⟨z.installed,z.slot.trans l₀.symm,iff_of_false o t⟩
  intro j k x b e y
  have w := le_antisymm e (h.between r x.right (b.trans_lt x.lt))
  rw [w,l] at y
  exact ((pos_one A).ne' y).elim

theorem supply (y : ¬start A s i) (p : Previous A T C n t)
    (g : Gate A (block A T C n) T) :
    Supply A (block A T C n) T t := by
  let K := block A T C n
  have a := (silent v.previous).ready
  have c := v.duet y
  have side := c.side a.1 (p.live a).1 p g a
  have top := added_cold v.1 d
  have r := p.last c.literal (fun h => (top h).elim)
  have cold : ¬hot A t (tip A t) := by
    rcases p with ⟨_,h⟩|⟨_,_,b⟩
    · rw [h];exact top
    exact mt b.tipHot.mp top
  have old : ¬hot A T (q A T (pivot A C)) := by
    intro z
    obtain ⟨_,e,l,_⟩ := control_low d A s i
    have m := (tack v.1 d).keep v.1.live.1.stem v.1.edge
    rw [e,m.qeq] at z
    have w := ((tack v.1 d).node v.1.live.1.stem v.1.edge.right).slot v.1.edge.right
    exact (pos_one A).ne' ((w.symm.trans v.1.slot).symm.trans (a.1.next _ _ m z).2)
  refine ⟨side.low,side.rows,?_,?_,fun h => (cold h).elim⟩
  · have e := a.1.stem.parent _ c.cut c.pos
    rw [blockP c.literal,c.site g e.left (a.1.stem.tight _ _ _ e c.first c.lt) e.lt,c.endAt]
    exact r
  rw [blockP c.literal]
  exact iff_of_false cold old

end Plant
#print axioms Plant.duet
#print axioms Plant.supply
end
end GapStudy.ThreeSort.Local.Arith.Moves.Siblings
