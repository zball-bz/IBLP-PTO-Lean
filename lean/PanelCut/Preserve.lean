import PanelCut.Prune

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m a c : A.N}

theorem Agrees.symm (a : Agrees A s t n) : Agrees A t s n :=
  ⟨fun _ p l => (a.rows _ p l).symm,fun _ l => (a.before _ l).symm⟩

theorem Agrees.through (a : Agrees A s t n) (l : i≤n) : Agrees A s t i :=
  ⟨fun _ p e => a.rows _ p (e.trans_le l),fun _ e => a.before _ (e.trans_le l)⟩

theorem relay_agree (A : World) (s t n r y b : A.N) :
    Agrees A s t n → Route A s → Ray A s r y b → b<n → Ray A t r y b := by
  refine strong5 (F:=fun A s t n r y b => Agrees A s t n → Route A s → Ray A s r y b → b<n → Ray A t r y b)
    (by intros;route_form) A s t n r y ?_ b
  intro b ih a w d l
  obtain ⟨m,z,h⟩ := d.active
  have e := a.before _ l
  have t0 := (w.link _ m z).pLt
  have o := (zero_bound _ _).trans_lt t0
  have q := a.rows b o l
  apply ray_iff.mpr
  refine ⟨e.on.mp m,(e.hot m).mp z,h.trans_eq (e.rho m z),?_⟩
  rcases d.cases w with j|⟨_,c⟩
  · left;rw [Moves.e,←q];exact j
  right;rw [p,←q]
  exact ih _ t0 a w c (t0.trans l)


theorem Agrees.ray (a : Agrees A s t n) (w : Route A s) (d : Ray A s r y b) (l : b<n) :
    Ray A t r y b := relay_agree _ _ _ _ _ _ _ a w d l

theorem Common.relayEnd (a : Common A s t b) (w : Route A s)
    (d : closed A s (rho A t b) b) (z : hot A t b) :
    closed A t (rho A t b) b := by
  have g : Ray A s (rho A t b) (rho A t b) b := d
  have l := (w.link _ g.active.1 g.active.2.1).pLt
  have e := a.rows _ ((zero_bound _ _).trans_lt l) le_rfl
  apply ray_iff.mpr
  refine ⟨(a.marked _ le_rfl).mp g.active.1,z,le_rfl,?_⟩
  rcases g.cases w with h|⟨_,t⟩
  · left;rw [Moves.e,←e];exact h
  right;rw [p,←e];exact a.agree.ray w t l

theorem Common.symm (a : Common A s t n) : Common A t s n :=
  ⟨fun _ p e => (a.rows _ p e).symm,fun _ e => (a.marked _ e).symm,fun _ e => (a.before _ e).symm⟩

namespace Prune
variable (d : Prune A s t)
include d

theorem last : on A t (tip A t) := (d.common.marked _ le_rfl).mp d.endAt
theorem sub (h : on A t i) : on A s i := (d.common.marked _ (d.bounds _ h)).mpr h
theorem inside (h : on A s i) (l : i≤tip A t) : on A t i := (d.common.marked _ l).mp h
theorem step (g : edge A t i j) : edge A s i j := d.common.symm.edges g (d.bounds _ g.right)
theorem choice (m : on A t i) : Change A s t i := by
  rcases (d.bounds i m).eq_or_lt with eq|e
  · rw [eq];exact d.tail.change
  have u := (d.common.before i e).symm
  exact .inl ⟨u.slot m,u.start m⟩

theorem stem (a : Stem A s) : Stem A t := by
  have root := d.inside a.root (zero_bound _ _)
  refine ⟨?_,root,d.last,d.bounds,?_,fun _ _ _ e n l => a.tight _ _ _ (d.step e) (d.sub n) l,
    (d.choice root).first a.first,?_,fun _ m => (d.choice m).begins (a.begins _ (d.sub m))⟩
  · intro i u
    rw [d.raw];exact a.bounded _ (d.sub u)
  · intro i m p
    rw [q,d.raw]
    exact d.common.edges (a.parent _ (d.sub m) p) (d.bounds _ m)
  intro i j e
  have l := e.lt.trans_le (d.bounds _ e.right)
  rw [(d.common.before _ l).symm.slot e.left]
  rcases d.choice e.right with ⟨q,_⟩|⟨_,q,_⟩|⟨_,q,_⟩
  · rw [q];exact a.follow _ _ (d.step e)
  · exact .inl q
  exact .inl q

theorem hotLink (a : Route A s) (m : on A t i) (z : hot A t i) : Hot A t i := by
  have b := d.bounds _ m
  have h : hot A s i ∧ closed A s (rho A t i) i := by
    rcases b.eq_or_lt with eq|l
    · subst i;exact d.tail.pending z
    have e := (d.common.before i l).symm
    have q := (e.hot m).mp z
    rw [e.rho m z];exact ⟨q,(a.link _ (d.sub m) q).stack⟩
  have g := a.link _ (d.sub m) h.1
  have c : Common A s t i :=
    ⟨fun _ p l => d.common.rows _ p (l.trans b),fun _ l => d.common.marked _ (l.trans b),
      fun _ l => d.common.before _ (l.trans_le b)⟩
  refine ⟨?_,?_,?_,mt ((d.choice m).active z).2.mp g.cont,c.relayEnd a h.2 z⟩
  · rw [p,e,d.raw];exact c.edges g.source g.eLt.le
  · obtain ⟨x,n,l,h,r⟩ := g.opens
    have u := d.inside n (h.trans b)
    rw [e,d.raw]
    exact ⟨x,u,l,h,(d.choice u).keep (a.stem.begins _ n) r⟩
  rw [e,d.raw]
  exact ((c.before _ g.eLt).slot g.source.right).symm.trans g.boundary

theorem route (a : Route A s) : Route A t := by
  refine ⟨d.stem a.stem,fun _ e h => d.hotLink a e h,?_⟩
  intro i j e h
  have f := (d.common.before _ (e.lt.trans_le (d.bounds _ e.right))).symm
  have q := a.next _ _ (d.step e) ((f.hot e.left).mp h)
  rw [p,d.raw,f.rho e.left h]
  exact ⟨q.1,(d.choice e.right).first q.2⟩

theorem live (a : Live A s) : Live A t := by
  refine ⟨d.route a.1,?_,by rw [d.raw];exact a.2.2⟩
  rw [Covers,d.raw]
  intro i v x m l h b e p
  exact d.inside (a.2.1 i v x (d.sub m) l h b e p) (p.le.trans (d.bounds _ m))

#print axioms live
end Prune

end
end GapStudy.ThreeSort.Local.Arith.Moves
