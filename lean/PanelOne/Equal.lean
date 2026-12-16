import PanelOne.Rows

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem Stem.firstOf (d : Stem A s) (a : on A s x) (b : on A s y) (l : x<y)
    (z : edge A s x i) : atStep A x (Moves.between A (raw A s) x y) y 1=i :=
  d.unique (arc_exists A _ _ _ d a b l).head z

namespace Previous
variable (d : Previous A s r n t)
local notation "K" => block A s r n
include d

theorem oldLeg (a : Literal A r) (g : Gate A K s) (w : Route A s) (v : Route A t)
    (m : on A s j) (lo : 0<j) (l : j<minPt A r) : Leg A K s t j := by
  have y := (w.stem.parent _ m lo).lt
  have b := g.le
  rw [blockBase a,blockP a] at b
  have e := (d.first w a m lo (l.trans_le b) l.le).1
  have u := d.low a m l
  have p := g.old (i:=j) (by rw [blockBase a];exact l)
  have q0 := g.old (i:=q A s j) (by rw [blockBase a];exact y.trans l)
  have x : part A K s t j 1=j := by
    rw [part,mid,q0,p]
    exact v.stem.firstOf e.left e.right y e
  refine ⟨fun z => by rw [x,u.slot,z],?_,fun _ _ => x⟩
  intro z
  rw [q0,p]
  exact shut.single v.stem e (mt u.start.mp z)

theorem fullLow (a : Literal A r) (g : Gate A K s)
    (w : Route A s) (v : Route A t) (eq : minPt A r=pivot A r) : LowSide A K s t := by
  rw [LowSide_iff,blockP a,←eq]
  refine ⟨?_,fun _ => d.oldLeg a g w v,?_⟩
  · intro i m l
    rw [g.old (by rw [blockBase a];exact l)]
    exact d.low a m l
  intro i m l z
  rw [Rejoin,g.old (by rw [blockBase a];exact l)]
  have p := d.early a m (l.trans_eq eq) z
  rwa [d.fixed a l] at p

theorem twoSide (a : Literal A r) (g : Gate A K s)
    (q0 : Live A s) (eq : minPt A r=pivot A r) : ImageSide A K s t := by
  have w := q0.1
  have b := g.cut
  have l := g.pos
  rw [blockP a] at b l
  have e := w.stem.parent _ b l
  refine ⟨d.table q0,d.fullLow a g w (d.live q0).1 eq,?_⟩
  rw [blockP a]
  intro z
  have c := g.hotBelow w e.left z (by rw [blockP a];exact e.lt)
  rw [blockBase a] at c
  have x := e.lt.trans_eq eq.symm
  have f := d.replaced a (w.link _ e.left z).stack c.2
  rw [d.fixed a x] at f
  rw [g.old (by rw [blockBase a];exact x)]
  exact f

end Previous

theorem two_usual (w : Route A s) (h : Reach A (append A (raw A s) (two A (tip A s) (nxt A s)))) :
    Usual A s (two A (tip A s) (nxt A s)) := by
  obtain ⟨d,c,e,_⟩ := two_read A (tip A s) (nxt A s)
  rw [Usual_iff,c,e]
  refine ⟨d,h,w.stem.top,w.stem.top,?_,fun _ _ l b => (l.not_ge b).elim,
    fun _ _ a b => (b.not_ge a).elim⟩
  intro i m u v
  rw [e] at u;rw [c] at v
  exact (v.not_ge u).elim

theorem three_usual (w : Route A s) (e : edge A s i (tip A s)) (b : slot A s (tip A s)=1)
    (h : Reach A (append A (raw A s) (three A i (tip A s) (nxt A s)))) :
    Usual A s (three A i (tip A s) (nxt A s)) := by
  obtain ⟨d,c,f,_,_,g⟩ := three_read A i (tip A s) (nxt A s)
  rw [Usual_iff,c,f]
  refine ⟨d,h,w.stem.top,e.left,?_,shut.single w.stem e
    (fun z => (pos_one A).ne' (b.symm.trans (w.stem.begins _ w.stem.top z))),?_⟩
  · intro j m l t
    have z := le_antisymm (w.stem.tight _ _ _ e m (t.trans_eq c)) (f.symm.trans_le l)
    subst j;exact g e.lt l t
  intro j m l u z
  have t := le_antisymm (w.stem.tight _ _ _ e m u) l
  subst j
  exact ((pos_one A).ne' (b.symm.trans (w.next _ _ e z).2)).elim

#print axioms Previous.twoSide
#print axioms three_usual

end
end GapStudy.ThreeSort.Local.Arith.Moves
