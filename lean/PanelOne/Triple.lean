import PanelOne.Sites

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! A long three-point row uses a horizontal change of the last
exit. Reflection of set labels keeps the same numerical board. -/
variable {A : World} {s t u v w x y i j k b r l n m : A.N}

structure ThreeWay (A : World) (s r : A.N) : Prop where
  edge : edge A s (minPt A r) (pivot A r)
  endAt : tip A s=pivot A r
  one : slot A s (pivot A r)=1
  cold : ¬hot A s (tip A s)
  pair : mate A s r (minPt A r)=pivot A r

theorem ThreeWay_iff {A : World} {s r : A.N} : ThreeWay A s r ↔
    (edge A s (minPt A r) (pivot A r)) ∧
    (tip A s=pivot A r) ∧
    (slot A s (pivot A r)=1) ∧
    (¬hot A s (tip A s)) ∧
    (mate A s r (minPt A r)=pivot A r) := by
  constructor
  · intro t;exact ⟨t.edge,t.endAt,t.one,t.cold,t.pair⟩
  rintro ⟨v0,v1,v2,v3,v4⟩
  exact ⟨v0,v1,v2,v3,v4⟩

theorem ThreeWay_def {Γ : Context} {s r : Value Γ} (h0 : Term Γ s) (h1 : Term Γ r) :
    Def Γ (fun A ctx => ThreeWay A (s A ctx) (r A ctx)) := by
  simp only [ThreeWay_iff]
  route_form


def highThree (A : World) (s r t : A.N) :=
  raise A t (tip A t) (flag A s (minPt A r))
theorem highThree_def {Γ : Context} {s r t : Value Γ} (h0 : Term Γ s) (h1 : Term Γ r) (h2 : Term Γ t) :
    Term Γ (fun A ctx => highThree A (s A ctx) (r A ctx) (t A ctx)) := by
  unfold highThree
  route_form


theorem threeWay (e : edge A s i (tip A s)) (b : slot A s (tip A s)=1)
    (c : ¬hot A s (tip A s)) : ThreeWay A s (three A i (tip A s) (nxt A s)) := by
  obtain ⟨_,h,q,_⟩ := three_read A i (tip A s) (nxt A s)
  rw [ThreeWay_iff,h,q]
  exact ⟨e,rfl,b,c,mate_three A _ _ _ e.lt⟩

namespace ThreeWay
variable (d : ThreeWay A s r) (w0 : Route A s)
include d w0
theorem slots : slot A s (minPt A r)=0 := by
  have q := w0.stem.follow _ _ d.edge
  have v := q.resolve_left (fun h => (pos_one A).ne (h.symm.trans d.one))
  apply add_right_cancel (b:=1)
  rw [zero_add,add_one,←v,d.one]

theorem innerCold : ¬hot A s (minPt A r) :=
  fun h => (pos_one A).ne' (d.one.symm.trans (w0.next _ _ d.edge h).2)

variable (a : Literal A r) (g : Gate A (block A s r n) s) (z : Previous A s r n t)
local notation "K" => block A s r n
local notation "H" => highThree A s r t
include a g z
omit w0 in
theorem image_tip : tip A t=φ A K (minPt A r) := by
  rw [site_eq a g d.edge.left le_rfl d.edge.lt,d.pair,z.last a (fun p => (d.cold p).elim),d.endAt]

omit g w0 in
theorem high_slot : slot A t (tip A t)=1 := by
  rw [z.last a (fun p => (d.cold p).elim),d.endAt,(z.point d.edge.right).slot,d.one]

omit g in
theorem old_below (v0 : Route A t) : minPt A r < tip A t := by
  rw [z.last a (fun p => (d.cold p).elim),d.endAt]
  apply lt_of_le_of_lt _ (z.strict d.edge.left d.edge.right d.edge.lt)
  rcases (zero_bound A (minPt A r)).eq_or_lt with b|b
  · exact b.ge.trans (zero_bound _ _)
  have c := (z.first w0 a d.edge.left b d.edge.lt le_rfl).1
  have p := w0.stem.parent _ d.edge.left b
  have y := z.strict p.left d.edge.left p.lt
  rw [z.fixed a p.lt] at y
  exact v0.stem.between c (z.point d.edge.left).marked y

omit w0 g in
theorem changed (v0 : Route A t) : Prune A t H :=
  raise_prune v0.stem v0.stem.top (.inl (by rw [d.high_slot a z];exact (pos_one A).ne'))

omit d w0 a g z in
theorem edits (v0 : Route A t) : Edited A t (tip A t) 0 (flag A s (minPt A r)) 0 0 H :=
  trim_correct v0.stem v0.stem.top _ _ _ _

theorem icons (v0 : Route A t) (m : on A s i) (p : i<pivot A r) : Icon A s H i (φ A K i) := by
  have u := edits (s:=s) (r:=r) v0
  rcases (w0.stem.tight _ _ _ d.edge m p).eq_or_lt with eq|e
  · rw [eq,←d.image_tip a g z]
    exact ⟨u.endAt.marked,u.endAt.slot.trans (d.slots w0).symm,u.endAt.start⟩
  have f := z.low a m e
  have b := u.early _ (e.trans (d.old_below w0 a z v0))
  rw [g.old (by rw [blockBase a];exact e)]
  exact ⟨b.on.mp f.marked,(b.slot f.marked).symm.trans f.slot,
    (b.start f.marked).symm.trans f.start⟩

#print axioms icons
end ThreeWay

end
end GapStudy.ThreeSort.Local.Arith.Moves
