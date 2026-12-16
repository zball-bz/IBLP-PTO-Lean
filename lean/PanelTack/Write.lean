import PanelTack.Head

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
variable {o h : A.N}

structure Written (A : World) (s x n o h r t : A.N) : Prop where
  norm : Normalize A t
  rows : raw A t=x
  endAt : tip A t=nxt A s
  early : Agrees A s t (nxt A s)
  installed : on A t (nxt A s)
  slot : slot A t (nxt A s)=n
  start : start A t (nxt A s) ↔ o≠0
  hot : hot A t (nxt A s) ↔ h≠0
  rho : h≠0 → rho A t (nxt A s)=r
  only : ∀ i, on A t i → on A s i ∨ i=nxt A s

theorem Written_iff {A : World} {s x n o h r t : A.N} : Written A s x n o h r t ↔
    (Normalize A t) ∧
    (raw A t=x) ∧
    (tip A t=nxt A s) ∧
    (Agrees A s t (nxt A s)) ∧
    (on A t (nxt A s)) ∧
    (slot A t (nxt A s)=n) ∧
    (start A t (nxt A s) ↔ o≠0) ∧
    (hot A t (nxt A s) ↔ h≠0) ∧
    (h≠0 → rho A t (nxt A s)=r) ∧
    (∀ i, on A t i → on A s i ∨ i=nxt A s) := by
  constructor
  · intro t;exact ⟨t.norm,t.rows,t.endAt,t.early,t.installed,t.slot,t.start,t.hot,t.rho,t.only⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩

theorem Written_def {Γ : Context} {s x n o h r t : Value Γ} (h0 : Term Γ s) (h1 : Term Γ x) (h2 : Term Γ n) (h3 : Term Γ o) (h4 : Term Γ h) (h5 : Term Γ r) (h6 : Term Γ t) :
    Def Γ (fun A ctx => Written A (s A ctx) (x A ctx) (n A ctx) (o A ctx) (h A ctx) (r A ctx) (t A ctx)) := by
  simp only [Written_iff]
  route_form


theorem put_entry (a : initial A (raw A s) x)
    (b : nxt A s≤size A x) (n o h r : A.N) :
    Written A s x n o h r (put A s x n o h r) := by
  let i := nxt A s
  let z := entry A n o h r
  let E := extend A s x i n o h r
  have head : raw A E=x := A.raw.left_pair ..
  have atEnd : tip A E=i := by rw [tip];unfold E extend;rw [A.raw.right_pair,A.raw.left_pair]
  have high {j} (l : on A E j) : j ≤ i := by
    apply le_of_not_gt
    intro e
    exact fork_more e s z ((same_entry (show item A E j=_ from entry_same)).on.mp l)
  have g := same_normal A E (fun _ c => (high c).trans (b.trans_eq (congrArg _ head.symm)))
  have p := endpoint_read (s:=s) (x:=x) (i:=i) (n:=n) (o:=o) (h:=h) (r:=r)
  have f := p.keep (g.item _)
  have y : raw A (normalizeBoard A E)=x := g.raw.symm.trans head
  have coords (j) (l : j < i) : Identical A s (normalizeBoard A E) j :=
    (fork_below l s z).trans ((same_entry (show item A E j=_ from entry_same).symm).trans (g.item _))
  refine ⟨g.clean_eq.symm,y,g.tip.symm.trans atEnd,⟨?_,coords⟩,f.marked,f.slot,f.start,f.hot,f.rho,?_⟩
  · intro j l p
    change row A _ _=row A (raw A (normalizeBoard A E)) _
    rw [y];exact old_marks a _ l p
  intro j k
  rcases (high ((g.item j).on.mpr k)).eq_or_lt with e|e
  · exact .inr e
  exact .inl ((coords _ e).on.mpr k)

theorem put_correct (_w0 : Stem A s) (a : initial A (raw A s) x)
    (b : nxt A s≤size A x) (n o h r : A.N) :
    Written A s x n o h r (put A s x n o h r) := put_entry a b n o h r

theorem added (a : Live A s) (x n o h r : A.N) :
    Written A s (append A (raw A s) x) n o h r (addRow A s x n o h r) :=
  put_correct a.1.stem (initial_append _ _ _ a.2.2.canonical) (append_size ..).ge _ _ _ _

theorem Written.tack (d : Written A s x n o h r t) (w0 : Stem A s)
    (a : initial A (raw A s) x) (l : father A (row A x (nxt A s))=tip A s) : Tack A s t := by
  refine ⟨by rw [d.rows];exact a,d.early,d.endAt,d.only,?_,d.installed,w0.below w0.top,?_⟩
  · exact (d.early.before _ (w0.below w0.top)).on.mp w0.top
  rw [q,d.rows,l]

theorem added_tack (a : Live A s) (g : Literal A x) (u : father A x=tip A s)
    (n o h r : A.N) : Tack A s (addRow A s x n o h r) :=
  (added a x n o h r).tack a.1.stem (initial_append _ _ _ a.2.2.canonical)
    (by rw [nxt,append_read,g,u])

#print axioms put_correct
#print axioms added_tack

end
end GapStudy.ThreeSort.Local.Arith.Moves

