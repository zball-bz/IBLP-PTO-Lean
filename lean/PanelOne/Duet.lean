import PanelOne.LongSupply

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! For each red step in a usable short row, the first contributing
hot exit is no earlier than the pivot. This gives a star with its
actual descending-pivot witness in the extended diagram. -/
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem descends.stop (A : World) (x t : A.N) : descends A x t t :=
  ⟨cons A (nil A) t,0,nth_head ..,nth_head ..,fun i p => ((zero_bound A i).not_gt p).elim⟩
theorem descends.step (l : u<v) (e : pivot A (row A x v)=u) (d : descends A x u t) :
    descends A x v t := by
  obtain ⟨d,n,s,g,h⟩ := d
  refine ⟨cons A d v,A.raw.S n,nth_head ..,by rw [nth_cons,g],?_⟩
  intro i p
  rcases zero_or_next i with rfl|⟨i,rfl⟩
  · rw [nth_head,nth_cons,s]
    exact ⟨l,e⟩
  rw [nth_cons,nth_cons]
  exact h _ ((next_le ..).mp ((lt_next ..).mp p))

theorem ray_bottom (A : World) (s r y b : A.N) :
    Route A s → Ray A s y y b →
      ∃ t, strand A (append A (raw A s) r) (q A s y) t b ∧ e A s t=y ∧ on A s t ∧ hot A s t := by
  refine strong3 (F:=fun A s r y b => Route A s → Ray A s y y b →
      ∃ t, strand A (append A (raw A s) r) (q A s y) t b ∧ e A s t=y ∧ on A s t ∧ hot A s t)
    (by intros;route_form) A s r y ?_ b
  intro b ih w d
  obtain ⟨n,h,_⟩ := d.active
  have u := w.link _ n h
  have a := append_early A (raw A s) r b ((zero_bound _ _).trans_lt u.pLt) (w.stem.bounded _ n)
  rcases d.cases w with rfl|⟨_,l⟩
  · rw [u.source.qeq]
    exact ⟨b,⟨u.pLt,by rw [a],descends.stop ..⟩,rfl,n,h⟩
  obtain ⟨t,⟨m,z,v⟩,j,o,p0⟩ := ih _ u.pLt w l
  exact ⟨t,⟨m,z,v.step u.pLt (by rw [a])⟩,j,o,p0⟩

structure Duet (A : World) (s r : A.N) : Prop where
  literal : Literal A r
  reach : Reach A (append A (raw A s) r)
  cut : on A s (pivot A r)
  first : on A s (minPt A r)
  lt : minPt A r<pivot A r
  zero : slot A s (minPt A r)=0
  domain : ∀ i, on A s i → CanSend A r i
  shutL : shut A s (minPt A r) (pivot A r)
  far : minPt A r≤mate A s r (minPt A r)
  shutR : shut A s (mate A s r (minPt A r)) (tip A s)
  bridge : ¬start A s (minPt A r) → shut A s (minPt A r) (mate A s r (minPt A r))
  endAt : mate A s r (q A s (pivot A r))=tip A s
  dest : hot A s (tip A s) → rho A s (tip A s)=pivot A r
  pair : ∀ i, on A s i → minPt A r ≤ i → i<pivot A r → Icon A s s i (mate A s r i)
  red : ∀ i j, edge A s i j → minPt A r ≤ i → j≤pivot A r → slot A s j=0 → occurs A (mate A s r i) (marks A r) ∧ Ray A s j j (mate A s r i)

theorem Duet_iff {A : World} {s r : A.N} : Duet A s r ↔
    (Literal A r) ∧
    (Reach A (append A (raw A s) r)) ∧
    (on A s (pivot A r)) ∧
    (on A s (minPt A r)) ∧
    (minPt A r<pivot A r) ∧
    (slot A s (minPt A r)=0) ∧
    (∀ i, on A s i → CanSend A r i) ∧
    (shut A s (minPt A r) (pivot A r)) ∧
    (minPt A r≤mate A s r (minPt A r)) ∧
    (shut A s (mate A s r (minPt A r)) (tip A s)) ∧
    (¬start A s (minPt A r) → shut A s (minPt A r) (mate A s r (minPt A r))) ∧
    (mate A s r (q A s (pivot A r))=tip A s) ∧
    (hot A s (tip A s) → rho A s (tip A s)=pivot A r) ∧
    (∀ i, on A s i → minPt A r ≤ i → i<pivot A r → Icon A s s i (mate A s r i)) ∧
    (∀ i j, edge A s i j → minPt A r ≤ i → j≤pivot A r → slot A s j=0 → occurs A (mate A s r i) (marks A r) ∧ Ray A s j j (mate A s r i)) := by
  constructor
  · intro t;exact ⟨t.literal,t.reach,t.cut,t.first,t.lt,t.zero,t.domain,t.shutL,t.far,t.shutR,t.bridge,t.endAt,t.dest,t.pair,t.red⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14⟩

theorem Duet_def {Γ : Context} {s r : Value Γ} (h0 : Term Γ s) (h1 : Term Γ r) :
    Def Γ (fun A ctx => Duet A (s A ctx) (r A ctx)) := by
  simp only [Duet_iff]
  route_form


namespace Duet
variable (d : Duet A s r)
include d

theorem pos : 0<pivot A r := (zero_bound _ _).trans_lt d.lt

theorem usual (w : Route A s) : Usual A s r := by
  refine ⟨d.literal,d.reach,d.cut,d.first,d.domain,d.shutL,?_⟩
  intro i m lo hi z
  obtain ⟨j,g,l⟩ := w.stem.before m d.cut hi
  obtain ⟨a,h⟩ := d.red _ _ g lo l (w.next _ _ g z).2
  obtain ⟨v,c,p0,n,b⟩ := ray_bottom A s r _ _ w h
  rw [g.qeq] at c
  obtain ⟨x,f,t,u,o⟩ := (w.link _ n b).opens
  have h : pivot A r≤v := le_of_not_gt (fun y => d.shutL x f
    (lo.trans_lt (g.lt.trans (p0.symm.trans_lt t))) (u.trans y.le) o)
  rw [GoodStar,block_X,blockP d.literal,block_ctrl,d.literal]
  exact ⟨a,v,h,c⟩

theorem strict (a : on A s i) (c : on A s j) (l : i<j) : mate A s r i<mate A s r j :=
  mate_strict A _ _ _ _ d.reach d.literal (d.domain _ a) (d.domain _ c) l

theorem site (g : Gate A (block A s r n) s) (a : on A s i)
    (lo : minPt A r ≤ i) (hi : i<pivot A r) :
    φ A (block A s r n) i=prev A (block A s r n) (mate A s r i) :=
  site_eq d.literal g a lo hi

theorem point (v0 : Previous A s r n t) (g : Gate A (block A s r n) s)
    (a : on A s i) (l : i<pivot A r) : Icon A s t i (φ A (block A s r n) i) := by
  rcases lt_or_ge i (minPt A r) with low|high
  · rw [g.old (by rw [blockBase d.literal];exact low)]
    exact v0.low d.literal a low
  rw [d.site g a high l]
  have u := d.pair _ a high l
  have e := v0.point u.marked
  exact ⟨e.marked,e.slot.trans u.slot,e.start.trans u.start⟩

#print axioms usual
#print axioms point
end Duet

end
end GapStudy.ThreeSort.Local.Arith.Moves
