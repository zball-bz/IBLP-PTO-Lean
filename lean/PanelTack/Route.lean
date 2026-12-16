import PanelTack.Write

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
def Refs (A : World) (s x : A.N) :=
  ∀ i, nxt A s ≤ i → i≤size A x → ∀ j, occurs A j (pts A (row A x i)) → j<nxt A s → on A s j
theorem Refs_def {Γ : Context} {s x : Value Γ} (h0 : Term Γ s) (h1 : Term Γ x) :
    Def Γ (fun A ctx => Refs A (s A ctx) (x A ctx)) := by
  unfold Refs
  route_form


def Successor (A : World) (s t : A.N) :=
  slot A t (nxt A s)=0 ∨ slot A t (nxt A s)=A.raw.S (slot A s (tip A s))
theorem Successor_def {Γ : Context} {s t : Value Γ} (h0 : Term Γ s) (h1 : Term Γ t) :
    Def Γ (fun A ctx => Successor A (s A ctx) (t A ctx)) := by
  unfold Successor
  route_form


namespace Tack
variable (d : Tack A s t) (w0 : Stem A s)
include d w0

theorem inOld (n : on A s i) : on A t i :=
  (d.early.before _ (w0.below n)).on.mp n
theorem node (n : on A s i) : Identical A s t i := d.early.before _ (w0.below n)
theorem keep (e : edge A s i j) : edge A t i j :=
  (d.early.common (w0.below e.right)).edges e le_rfl

theorem split (e : edge A t i j) : edge A s i j ∨ (i=tip A s ∧ j=nxt A s) := by
  rcases d.marked j e.right with h|rfl
  · exact .inl ((d.early.common (w0.below h)).symm.edges e le_rfl)
  exact .inr ⟨e.qeq.symm.trans d.last.qeq,rfl⟩

theorem limit (a : on A t i) : i≤nxt A s :=
  (d.marked _ a).elim (fun m => (w0.below m).le) Eq.le

theorem stem (size0 : nxt A s≤size A (raw A t)) (f : Successor A s t) (o : start A t (nxt A s) → slot A t (nxt A s)=0) :
    Stem A t := by
  have n := d.last.right
  refine ⟨?_,d.inOld w0 w0.root,by rw [d.endAt];exact n,
    fun _ a => (d.limit w0 a).trans_eq d.endAt.symm,?_,?_,?_,?_,?_⟩
  · intro i a
    exact (d.limit w0 a).trans size0
  · intro i m l
    rcases d.marked i m with p|rfl
    · rw [d.early.q l (w0.below p)]
      exact d.keep w0 (w0.parent _ p l)
    rw [d.last.qeq];exact d.last
  · intro i j x e m l
    have h := d.limit w0 e.right
    have a := (d.early.before x (l.trans_le h)).on.mpr m
    rcases d.split w0 e with old|⟨rfl,_⟩
    · exact w0.tight _ _ _ old a l
    exact w0.max _ a
  · exact ((d.node w0 w0.root).slot w0.root).symm.trans w0.first
  · intro i j e
    rcases d.split w0 e with old|⟨rfl,rfl⟩
    · rw [←(d.node w0 old.left).slot old.left,←(d.node w0 old.right).slot old.right]
      exact w0.follow _ _ old
    rw [←(d.node w0 w0.top).slot w0.top];exact f
  intro i m
  rcases d.marked _ m with h|rfl
  · rw [←(d.node w0 h).slot h,←(d.node w0 h).start h]
    exact w0.begins _ h
  exact o

omit w0 in
theorem route (a : Route A s) (size0 : nxt A s≤size A (raw A t))
    (f : Successor A s t) (o : start A t (nxt A s) → slot A t (nxt A s)=0)
    (prev : hot A s (tip A s) → p A t (nxt A s)=rho A s (tip A s) ∧ slot A t (nxt A s)=0)
    (now : hot A t (nxt A s) → Hot A t (nxt A s)) : Route A t := by
  have w := a.stem
  refine ⟨d.stem w size0 f o,?_,?_⟩
  · intro i n z
    rcases d.marked _ n with h|rfl
    · have b := d.node w h
      have u := (b.hot h).mpr z
      have e := a.link _ h u
      have l := (zero_bound _ _).trans_lt e.pLt
      have m := w.below h
      rw [Hot_iff,d.early.p l m,d.early.e l m,←b.rho h u]
      refine ⟨d.keep w e.source,?_,?_,mt (b.start h).mpr e.cont,d.early.ray a e.stack m⟩
      · obtain ⟨j,t,z,q,r⟩ := e.opens
        exact ⟨j,d.inOld w t,z,q,((d.node w t).start t).mp r⟩
      exact ((d.node w e.source.right).slot e.source.right).symm.trans e.boundary
    exact now z
  intro i j e z
  rcases d.split w e with p0|⟨rfl,rfl⟩
  · have b := d.node w p0.left
    have c := (b.hot p0.left).mpr z
    rw [d.early.p ((zero_bound _ _).trans_lt e.lt) (w.below p0.right),←b.rho p0.left c,
      ←(d.node w p0.right).slot p0.right]
    exact a.next _ _ p0 c
  have e0 := d.node w w.top
  have h := (e0.hot w.top).mpr z
  rw [←e0.rho w.top h]
  exact prev h

omit w0 in
theorem covers (w : Live A s) (a : Refs A s (raw A t)) : Covers A t := by
  intro i j x m lo b h e l
  have z := w.1.stem
  rcases lt_or_ge j (nxt A s) with p|p
  · have n := (d.early.before _ (b.trans_lt p)).on.mpr m
    rw [←d.early.rows _ lo p] at e
    exact d.inOld z (w.2.1 _ _ _ n lo b (lt_succ.mp p) e l)
  exact d.inOld z (a _ p h _ e (l.trans_le (d.limit z m)))

#print axioms route
#print axioms covers
end Tack

end
end GapStudy.ThreeSort.Local.Arith.Moves
