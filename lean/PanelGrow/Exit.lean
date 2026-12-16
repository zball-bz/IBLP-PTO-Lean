import PanelCell.Top

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Numerical exits for ordinary short rows. The new outgoing
mark, when present, is directed back to the old centre. -/
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

open scoped Classical in
def activeBit (A : World) (s i : A.N) : A.N := if slot A s i=0 then 1 else 0
theorem activeBit_def : DefBinary activeBit := fun _ _ _ a b =>
  if_def ((slot_def a b).eq zero_def) one_def zero_def
theorem activeBit_iff (A : World) (s i : A.N) : activeBit A s i≠0 ↔ slot A s i=0 := by
  unfold activeBit;split
  · next h => exact iff_of_true (pos_one A).ne' h
  next h => exact iff_of_false (not_not_intro rfl) h

abbrev shortStep (A : World) (s r : A.N) :=
  addRow A s r (slot A s (pivot A r)) 0 (activeBit A s (center A r)) (center A r)
abbrev quietStep (A : World) (s r : A.N) := addRow A s r (slot A s (pivot A r)) 0 0 (center A r)
theorem shortStep_def {Γ : Context} {s r : Value Γ} (h0 : Term Γ s) (h1 : Term Γ r) :
    Term Γ (fun A ctx => shortStep A (s A ctx) (r A ctx)) := by
  unfold shortStep
  route_form

theorem quietStep_def {Γ : Context} {s r : Value Γ} (h0 : Term Γ s) (h1 : Term Γ r) :
    Term Γ (fun A ctx => quietStep A (s A ctx) (r A ctx)) := by
  unfold quietStep
  route_form


theorem quiet_eq (d : slot A s (center A r)≠0) : shortStep A s r=quietStep A s r := by
  rw [shortStep,activeBit,if_neg d]

structure Exit (A : World) (s r t : A.N) : Prop where
  stamp : Written A s (pile A s r) (slot A s (pivot A r)) 0 (activeBit A s (center A r)) (center A r) t
  tack : Tack A s t

theorem Exit_iff {A : World} {s r t : A.N} : Exit A s r t ↔
    (Written A s (pile A s r) (slot A s (pivot A r)) 0 (activeBit A s (center A r)) (center A r) t) ∧
    (Tack A s t) := by
  constructor
  · intro t;exact ⟨t.stamp,t.tack⟩
  rintro ⟨v0,v1⟩
  exact ⟨v0,v1⟩

theorem Exit_def {Γ : Context} {s r t : Value Γ} (h0 : Term Γ s) (h1 : Term Γ r) (h2 : Term Γ t) :
    Def Γ (fun A ctx => Exit A (s A ctx) (r A ctx) (t A ctx)) := by
  simp only [Exit_iff]
  route_form

structure Liftable (A : World) (s r : A.N) : Prop where
  work : Work A s r
  live : Live A s
  openAt : start A s (head A r)
  cont : ¬start A s (center A r)

theorem Liftable_iff {A : World} {s r : A.N} : Liftable A s r ↔
    (Work A s r) ∧
    (Live A s) ∧
    (start A s (head A r)) ∧
    (¬start A s (center A r)) := by
  constructor
  · intro t;exact ⟨t.work,t.live,t.openAt,t.cont⟩
  rintro ⟨v0,v1,v2,v3⟩
  exact ⟨v0,v1,v2,v3⟩

theorem Liftable_def {Γ : Context} {s r : Value Γ} (h0 : Term Γ s) (h1 : Term Γ r) :
    Def Γ (fun A ctx => Liftable A (s A ctx) (r A ctx)) := by
  simp only [Liftable_iff]
  route_form


theorem Work.writes (d : Work A s r) (w : Live A s) : Exit A s r (shortStep A s r) :=
  ⟨added w _ _ _ _ _,added_tack w d.form.1 d.parent _ _ _ _⟩

theorem Work.attached (d : Work A s r) (w : Live A s)
    (h : hot A (shortStep A s r) (nxt A s) → Hot A (shortStep A s r) (nxt A s)) :
    Live A (shortStep A s r) := by
  have e := d.writes w
  refine added_live w d.form.1 d.form.2.1 d.parent d.refs _ _ _ _ ?_
  apply e.tack.route w.1 _ _ _ _ h
  · rw [e.stamp.rows,pile,append_size]
  · rw [Successor,e.stamp.slot];exact d.next w.1
  · exact fun t => (e.stamp.start.mp t rfl).elim
  intro a
  rw [p,e.stamp.rows,pile,nxt,append_read,d.form.1]
  exact ⟨(d.dest a).symm,e.stamp.slot.trans ((d.occurs w.1).mp a)⟩

namespace Exit
variable (a : Exit A s r t)
include a

theorem slot_eq : slot A t (nxt A s)=slot A s (pivot A r) := a.stamp.slot
theorem cont : ¬start A t (nxt A s) := fun h => a.stamp.start.mp h rfl
theorem burns : hot A t (nxt A s) ↔ slot A s (center A r)=0 :=
  a.stamp.hot.trans (activeBit_iff ..)
theorem fires (h : hot A t (nxt A s)) : rho A t (nxt A s)=center A r :=
  a.stamp.rho (a.stamp.hot.mp h)
theorem content (l : Literal A r) : row A (raw A t) (nxt A s)=r := by
  rw [a.stamp.rows,pile,nxt,append_read,l]
theorem grows : nxt A t=nxt A s+1 := by rw [nxt,a.stamp.rows,pile,append_size]
end Exit

namespace Liftable
variable (d : Liftable A s r)
include d

theorem less : center A r<head A r :=
  lt_of_le_of_ne d.work.form.middle (fun t => d.cont (t.symm ▸ d.openAt))

theorem writes : Exit A s r (shortStep A s r) := d.work.writes d.live

theorem attached : Live A (shortStep A s r) := by
  have g := d.work
  have p := d.writes
  have t := p.tack
  have w := d.live.1.stem
  apply g.attached d.live
  intro h
  have red := p.burns.mp h
  have f := p.content g.form.1
  have q : e A (shortStep A s r) (nxt A s)=center A r := congrArg (center A) f
  rw [Hot_iff,q,show Moves.p A (shortStep A s r) (nxt A s)=pivot A r from congrArg _ f]
  refine ⟨t.keep w g.central,⟨_,t.inOld w g.imageHead,d.less,(w.below g.imageHead).le,
    ((t.node w g.imageHead).start g.imageHead).mp d.openAt⟩,
    ((t.node w g.central.right).slot g.central.right).symm.trans red,p.cont,?_⟩
  exact Ray.one t.last.right h le_rfl (q.trans (p.fires h).symm)

end Liftable

theorem Work.silent (d : Work A s r) (w : Live A s) (c : slot A s (center A r)≠0) :
    Silent A s (shortStep A s r) :=
  let p := d.writes w
  let no := mt p.burns.mp c
  ⟨w,d.attached w (fun h => (no h).elim),p.stamp.norm,p.tack,no⟩

#print axioms Liftable.attached
#print axioms Work.silent

end
end GapStudy.ThreeSort.Local.Arith.Moves
