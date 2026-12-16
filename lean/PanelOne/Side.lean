import PanelOne.Duet

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! One usable row, with only the two sets of earlier position
equalities left to the interpretation. -/
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
namespace Duet
variable (d : Duet A s r) (w0 : Route A s) (t0 : Route A t)
variable (v0 : Previous A s r n t) (g : Gate A (block A s r n) s)
local notation "K" => block A s r n
include d w0 t0 v0 g

theorem legLeft (a : on A s i) (lo : 0 < i) (l : i≤minPt A r) :
    Leg A K s t i := by
  have e := w0.stem.parent _ a lo
  have b := e.lt.trans_le l
  have j := l.trans_lt d.lt
  have p := d.point v0 g a j
  obtain ⟨y,f⟩ := v0.first w0 d.literal a lo j l
  have left := g.old (i:=q A s i) (by rw [blockBase d.literal];exact b)
  have right := g.strict e.left a e.lt
  rw [left] at right
  have fix : part A K s t i 1=i := by
    rw [part,mid,left]
    exact t0.stem.firstOf y.left p.marked right y
  refine ⟨by rw [fix];exact f,?_,fun _ _ => fix⟩
  intro o
  rw [left]
  have u := v0.segment e.left a e.lt.le (shut.single w0.stem e o)
  rw [v0.fixed d.literal b] at u
  rcases l.eq_or_lt with rfl|l
  · have e' := d.pair _ d.first le_rfl d.lt
    have c := v0.segment d.first e'.marked d.far (d.bridge o)
    rw [d.site g d.first le_rfl d.lt]
    exact u.join c
  rw [v0.fixed d.literal l] at u
  rw [g.old (by rw [blockBase d.literal];exact l)]
  exact u

theorem legRight (m : on A s j) (l : minPt A r<j) (h : j<pivot A r) :
    Leg A K s t j := by
  have e := w0.stem.parent _ m ((zero_bound _ _).trans_lt l)
  have a := w0.stem.tight _ _ _ e d.first l
  have z := e.lt
  have x := d.site g e.left a (z.trans h)
  have y := d.site g m l.le h
  have f := (d.pair _ e.left a (z.trans h)).marked
  have p := (d.pair _ m l.le h).marked
  have b := d.strict e.left m z
  refine ⟨?_,?_,fun _ k => (l.not_ge (by rwa [blockBase d.literal] at k)).elim⟩
  · intro b0
    have t1 := (d.red _ _ e a h.le b0).2
    obtain ⟨y0,q,c⟩ := v0.rayHead e t1
    have t2 := arc_exists A _ _ _ t0.stem (v0.point f).marked (v0.point p).marked
      (v0.strict f p b)
    rw [part,mid,x,y]
    exact (t0.next _ _ t2.head c.active.2.1).2
  intro _
  rw [x,y]
  apply v0.segment f p b.le
  apply d.shutR.sub _ (w0.stem.max _ p)
  rcases a.eq_or_lt with e|e
  · rw [e]
  exact (d.strict d.first (w0.stem.parent _ m ((zero_bound _ _).trans_lt l)).left e).le

theorem relay (m : on A s i) (l : i<pivot A r) (h : hot A s i) :
    Rejoin A K s t i := by
  obtain ⟨j,u,q⟩ := w0.stem.before m d.cut l
  have low := v0.early d.literal m l h
  rw [Rejoin]
  rcases lt_or_ge i (minPt A r) with small|big
  · rw [g.old (by rw [blockBase d.literal];exact small)]
    rwa [v0.fixed d.literal small] at low
  rw [d.site g m big l]
  obtain ⟨y,b,p⟩ := v0.rayHead u (d.red _ _ u big q (w0.next _ _ u h).2).2
  have z := (t0.link _ low.active.1 low.active.2.1).dest t0
  have e := (low.active.2.2.trans_lt (z.2.2.2.2.trans b.lt)).le
  rw [←b.qeq] at low
  exact low.join (p.relax e) t0

omit t0 in
theorem closes (h : hot A s (q A s (pivot A r))) :
    closed A t (rho A s (q A s (pivot A r))) (φ A K (q A s (pivot A r))) := by
  have e := w0.stem.parent _ d.cut d.pos
  have lo := w0.stem.tight _ _ _ e d.first d.lt
  have p := (d.red _ _ e lo le_rfl (w0.next _ _ e h).2).2
  have low := (g.hotBelow w0 e.left h (by rw [blockP d.literal];exact e.lt)).2
  rw [blockBase d.literal] at low
  have a : Ray A s (rho A s (q A s (pivot A r))) (rho A s (q A s (pivot A r)))
      (q A s (pivot A r)) := (w0.link _ e.left h).stack
  rw [d.site g e.left lo e.lt]
  exact v0.replaced d.literal (a.join (p.relax (low.trans d.lt).le) w0) low

theorem side (w : Live A s) : ImageSide A K s t := by
  refine ⟨v0.table w,⟨?_,?_,?_⟩,?_⟩
  · rw [blockP d.literal]
    exact fun _ => d.point v0 g
  · rw [blockP d.literal]
    intro i m p z
    rcases lt_or_ge (minPt A r) i with l|l
    · exact d.legRight w0 t0 v0 g m l z
    exact d.legLeft w0 t0 v0 g m p l
  · rw [blockP d.literal]
    exact fun _ => d.relay w0 t0 v0 g
  rw [blockP d.literal];exact d.closes w0 v0 g

omit w0 t0 in
theorem supply (w : Live A s) :
    Given A K s t (provision A K s t) :=
  (d.side w.1 (v0.live w).1 v0 g w).supply g w.1 (v0.live w).1

#print axioms side
#print axioms supply
end Duet

end
end GapStudy.ThreeSort.Local.Arith.Moves
