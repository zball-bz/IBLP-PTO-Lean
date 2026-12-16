import PanelOne.Triple

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
namespace ThreeWay
variable (d : ThreeWay A s r) (w0 : Route A s)
variable (a : Literal A r) (g : Gate A (block A s r n) s) (z0 : Previous A s r n t)
local notation "K" => block A s r n
local notation "H" => highThree A s r t
include d w0 a g z0

theorem leg (t0 : Route A t) (m : on A s j) (lo : 0<j) (hi : j<pivot A r) :
    Leg A K s H j := by
  have cm := (edits (s:=s) (r:=r) t0).common t0.stem.top
  have w := (d.changed a z0 t0).stem t0.stem
  have endAt := d.image_tip a g z0
  have small := w0.stem.tight _ _ _ d.edge m hi
  have lt := d.old_below w0 a z0 t0
  have h := small.trans_lt lt
  have e := w0.stem.parent _ m lo
  have f := e.lt.trans_le small
  obtain ⟨y0,u⟩ := z0.first w0 a m lo hi small
  have y := cm.edges y0 h.le
  have x := g.old (i:=q A s j) (by rw [blockBase a];exact f)
  have fix : part A K s H j 1=j := by
    rw [part,mid,x]
    have b := g.strict e.left m e.lt
    rw [x] at b
    exact w.firstOf y.left (d.icons w0 a g z0 t0 m hi).marked b y
  refine ⟨fun j0 => ?_,?_,fun _ _ => fix⟩
  · rw [fix,←(cm.before j h).slot y0.right,u j0]
  intro no
  rw [x]
  have v := z0.segment e.left m e.lt.le (shut.single w0.stem e no)
  rw [z0.fixed a f] at v
  rcases small.eq_or_lt with eq|l
  · subst j
    have c := z0.segment d.edge.left d.edge.right d.edge.lt.le (shut.single w0.stem d.edge
      (fun y => (pos_one A).ne' (d.one.symm.trans (w0.stem.begins _ d.edge.right y))))
    have b := v.join c
    have p : tip A t=prev A K (pivot A r) := by
      rw [z0.last a (fun p => (d.cold p).elim),d.endAt]
    rw [←p] at b
    rw [←endAt]
    intro i m l u
    rcases u.eq_or_lt with rfl|j
    · exact mt (edits (s:=s) (r:=r) t0).endAt.start.mp no
    have q := (cm.before i j).symm
    exact mt (q.start m).mp (b _ (q.on.mp m) l j.le)
  rw [z0.fixed a l] at v
  rw [g.old (by rw [blockBase a];exact l)]
  exact cm.agree.shut h v

theorem relay (t0 : Route A t) (m : on A s j) (hi : j<pivot A r)
    (h : hot A s j) : Rejoin A K s H j := by
  have lt := d.old_below w0 a z0 t0
  have small := w0.stem.tight _ _ _ d.edge m hi
  have l := lt_of_le_of_ne small (fun y => d.innerCold w0 (y ▸ h))
  have c := z0.early a m hi h
  rw [z0.fixed a l] at c
  rw [Rejoin,g.old (by rw [blockBase a];exact l)]
  exact ((edits t0).common t0.stem.top).agree.ray t0 c (l.trans lt)

theorem supply (m : Live A s) : Supply A K s H := by
  have v0 := (z0.live m).1
  have c := edits (s:=s) (r:=r) v0
  have stop : ¬hot A H (tip A H) := by
    rw [c.tip];exact fun t => c.endAt.hot.mp t rfl
  rw [Supply_iff,LowSide_iff,blockP a,d.edge.qeq]
  exact ⟨⟨fun _ => d.icons w0 a g z0 v0,fun _ => d.leg w0 a g z0 v0,
    fun _ => d.relay w0 a g z0 v0⟩,c.rows.trans (z0.table m),
    c.tip.trans (d.image_tip a g z0),iff_of_false stop (d.innerCold w0),fun h => (stop h).elim⟩

#print axioms supply
end ThreeWay

end
end GapStudy.ThreeSort.Local.Arith.Moves
