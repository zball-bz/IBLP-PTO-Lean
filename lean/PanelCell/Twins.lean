import PanelCell.First

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! The cells of the first native member, including every newly
inserted column in a nonempty record. -/
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
namespace Scan
variable (d : Scan A s r k t)
include d

theorem size : countNew A k s=midLen A k s t (center A r) :=
  congrArg (len A) (cell_pad A _ _ _ _ d).1

theorem arc : Arc A t (φ A k (pivot A r)) (pad A k (nxt A s)) (φ A k (center A r)) := by
  rw [(cell_pad _ _ _ _ _ d).1]
  exact d.got.path d.work.central

theorem endAt : father A (baseRow A k s)=tip A t := by
  rw [(first_facts _ _ _ _ _ d).2.2.1,(cell_pad _ _ _ _ _ d).2,d.work.parent]
  by_cases p : hot A s (tip A s)
  · rw [d.got.warm p,d.work.dest p]
  have e := d.work.arrows _ _ _ d.work.form.last
  rw [d.got.cold p,d.blue _ e.right ((zero_bound _ _).trans_lt e.lt)
    (mt (d.work.occurs d.got.src.1).mpr p),add_zero]

theorem twins (c : Cell A r x y z) (h : j≤midLen A k s t y) :
    Icon A t t (part A k s t y j) (φ A k z+j) := by
  have p := d.work.twin _ _ _ c
  have e := d.work.arrows _ _ _ c
  rcases (zero_bound A j).eq_or_lt with eq|l
  · have a := d.got.icon p.marked
    have b := d.got.icon e.left
    rw [←eq,part,at_zero,e.qeq,add_zero]
    exact ⟨a.marked,a.slot.trans (p.slot.trans b.slot.symm),a.start.trans (p.start.trans b.start.symm)⟩
  obtain ⟨a,low,high⟩ := d.wide c (fun u => l.not_ge (h.trans_eq u))
  have q0 := d.got.old high
  have w := (d.work.red _ _ _ c a).2
  have m := q0.rayWidth w low
  have fresh := (q0.track.pass _ w.active.1 m.1 w.active.2.1).new j l (h.trans_eq m.2.symm)
  have b := cell_data _ _ _ _ _ _ d.work.form c
  have y0 := (zero_bound _ _).trans_lt e.lt
  have stop := (d.got.move e.right y0).cont
    (d.work.shutL _ e.right (b.1.trans_lt e.lt) b.2.2.1)
  have g := d.got.arc e.right y0
  have v := g.strict d.got.out.1.stem l (h.trans le_self_add)
  rw [at_zero] at v
  have cont : ¬start A t (part A k s t y j) :=
    stop _ (g.step h).left v (g.atLt d.got.out.1.stem h).le
  exact ⟨q0.rayOn w low h,q0.rayPosition w low l h,iff_of_false fresh.1 cont⟩

theorem slot_old (c : Cell A r x y z) (h : j≤midLen A k s t y)
    (a : slot A t (part A k s t y (j+1))=0) : slot A s y=0 := by
  have e := d.work.arrows _ _ _ c
  apply of_not_not
  intro k0
  have m := d.blue _ e.right ((zero_bound _ _).trans_lt e.lt) k0
  have v := le_antisymm h (m.trans_le (zero_bound _ _))
  rw [v,Reply.partEnd,(d.got.icon e.right).slot] at a
  exact k0 a

theorem hot (c : Cell A r x y z) (h : j≤midLen A k s t y)
    (a : slot A t (part A k s t y (j+1))=0) :
    tagged A (baseRow A k s) (φ A k z+j) ∧
      Ray A t (part A k s t y (j+1)) (part A k s t y (j+1)) (φ A k z+j) := by
  have g := d.slot_old c h a
  have r := (d.work.red _ _ _ c g).2
  constructor
  · rw [tagged,(first_facts _ _ _ _ _ d).2.2.2.2]
    exact cell_kept _ _ _ _ _ _ _ _ _ d c g h
  rcases lt_or_ge y (base A k) with b|b
  · have z := r.info d.got.src.1
    have m := d.got.narrow z.1 z.2.1 b
    have p0 := le_antisymm h (m.trans_le (zero_bound _ _))
    rw [p0,Reply.partEnd,d.got.verified.old b,m,add_zero]
    exact d.got.fixedRay r b
  exact (d.got.old (d.got.high r b)).carryRay r b h a

theorem decode (c : Cell A (baseRow A k s) v w b) :
    ∃ x y z j, Cell A r x y z ∧ column A k s t y z j v w b :=
  cell_origin _ _ _ _ _ _ _ _ d (((first_facts A k s r t d).2.2.2.1 v w b).mp c)

#print axioms decode
#print axioms twins
#print axioms hot
end Scan

end
end GapStudy.ThreeSort.Local.Arith.Moves
