import PanelCell.Faces

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

structure Work (A : World) (s r : A.N) : Prop where
  form : Form A s r
  arrows : ∀ x y z, Cell A r x y z → edge A s x y
  central : edge A s (pivot A r) (center A r)
  parent : father A r=tip A s
  zero : slot A s (minPt A r)=0
  shutL : shut A s (minPt A r) (pivot A r)
  shutR : shut A s (head A r) (tip A s)
  bridge : ¬start A s (minPt A r) → shut A s (minPt A r) (head A r)
  dest : hot A s (tip A s) → rho A s (tip A s)=pivot A r
  twin : ∀ x y z, Cell A r x y z → Icon A s s x z
  red : ∀ x y z, Cell A r x y z → slot A s y=0 → tagged A r z ∧ Ray A s y y z

theorem Work_iff {A : World} {s r : A.N} : Work A s r ↔
    (Form A s r) ∧
    (∀ x y z, Cell A r x y z → edge A s x y) ∧
    (edge A s (pivot A r) (center A r)) ∧
    (father A r=tip A s) ∧
    (slot A s (minPt A r)=0) ∧
    (shut A s (minPt A r) (pivot A r)) ∧
    (shut A s (head A r) (tip A s)) ∧
    (¬start A s (minPt A r) → shut A s (minPt A r) (head A r)) ∧
    (hot A s (tip A s) → rho A s (tip A s)=pivot A r) ∧
    (∀ x y z, Cell A r x y z → Icon A s s x z) ∧
    (∀ x y z, Cell A r x y z → slot A s y=0 → tagged A r z ∧ Ray A s y y z) := by
  constructor
  · intro t;exact ⟨t.form,t.arrows,t.central,t.parent,t.zero,t.shutL,t.shutR,t.bridge,t.dest,t.twin,t.red⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩

theorem Work_def {Γ : Context} {s r : Value Γ} (h0 : Term Γ s) (h1 : Term Γ r) :
    Def Γ (fun A ctx => Work A (s A ctx) (r A ctx)) := by
  simp only [Work_iff]
  route_form


theorem find_cell (A : World) (s r x i : A.N) :
    Work A s r → Stem A s → on A s x → minPt A r≤x →
      i<count A r → x<atN A r i → ∃ y z, Cell A r x y z := by
  refine strong3 (F:=fun A s r x i => Work A s r → Stem A s → on A s x → minPt A r≤x →
      i<count A r → x<atN A r i → ∃ y z, Cell A r x y z)
    (by intros;route_form) A s r x ?_ i
  intro i ih d h m a l u
  rcases zero_or_next i with rfl|⟨j,rfl⟩
  · rw [d.form.origin] at u
    exact (u.not_ge a).elim
  rw [←add_one] at l u
  have e : Cell A r (atN A r j) (atN A r (j+1)) (dst A r j) := ⟨_,l,rfl,rfl,rfl⟩
  rcases (h.tight _ _ _ (d.arrows _ _ _ e) m u).eq_or_lt with t|t
  · exact ⟨_,_,t.symm ▸ e⟩
  exact ih _ (succ_gt _) d h m a ((lt_succ.mpr le_rfl).trans l) t


namespace Work
variable (d : Work A s r)
include d

theorem first : on A s (minPt A r) := (d.arrows _ _ _ d.form.first).left
theorem cut : on A s (pivot A r) := d.central.left
theorem imageHead : on A s (head A r) := (d.twin _ _ _ d.form.first).marked
theorem lead : start A s (head A r) ↔ start A s (minPt A r) :=
  (d.twin _ _ _ d.form.first).start
theorem cell (h : Stem A s) (m : on A s x) (a : minPt A r≤x) (l : x<pivot A r) :
    ∃ y z, Cell A r x y z := by
  have p : 0<count A r := (pos_one A).trans_le ((add_right_more _ _ _).trans d.form.2.2.2)
  exact find_cell _ _ _ _ _ d h m a (tsub_lt_self p (pos_one _)) (l.trans_eq d.form.back.symm)

theorem refs : Mentions A s r := by
  intro i n l
  rcases all_points A _ _ _ d.form n l with eq|eq|⟨y,z,h⟩|⟨x,y,h⟩
  · rw [eq];exact d.cut
  · rw [eq];exact d.central.right
  · exact (d.arrows _ _ _ h).left
  exact (d.twin _ _ _ h).marked

theorem usable (w0 : Route A s) : Duet A s r := by
  have u := d.form.first
  have b := d.form.last
  have f := cell_data A _ _ _ _ _ d.form u
  have first := f.2.2.2.2.2.2
  refine ⟨d.form.1,d.form.2.1,d.cut,d.first,d.form.lt,d.zero,?_,d.shutL,
    by rw [first];exact d.form.lt.le.trans d.form.far.le,
    by rw [first];exact d.shutR,by rw [first];exact d.bridge,?_,d.dest,?_,?_⟩
  · intro i n a l
    obtain ⟨y,z,c⟩ := d.cell w0.stem n a l
    exact (cell_data _ _ _ _ _ _ d.form c).2.2.2.2.2.1 a l
  · rw [(d.arrows _ _ _ b).qeq]
    exact (cell_data _ _ _ _ _ _ d.form b).2.2.2.2.2.2.trans d.parent
  · intro i n a l
    obtain ⟨y,z,c⟩ := d.cell w0.stem n a l
    rw [(cell_data _ _ _ _ _ _ d.form c).2.2.2.2.2.2]
    exact d.twin _ _ _ c
  intro i j e a l h
  obtain ⟨y,z,c⟩ := d.cell w0.stem e.left a (e.lt.trans_le l)
  have eq := w0.stem.unique (d.arrows _ _ _ c) e
  rw [(cell_data _ _ _ _ _ _ d.form c).2.2.2.2.2.2]
  subst j;exact d.red _ _ _ c h

theorem occurs (w0 : Route A s) :
    hot A s (tip A s) ↔ slot A s (pivot A r)=0 := by
  constructor
  · intro h
    rw [←d.dest h]
    exact ((w0.link _ w0.stem.top h).dest w0).2.2.1
  intro h
  have t := (d.red _ _ _ d.form.last h).2.active.2.1
  rwa [d.parent] at t

theorem next (w0 : Route A s) :
    slot A s (pivot A r)=0 ∨ slot A s (pivot A r)=A.raw.S (slot A s (tip A s)) := by
  have q := (d.twin _ _ _ d.form.last).slot
  rw [d.parent] at q
  rw [q];exact w0.stem.follow _ _ (d.arrows _ _ _ d.form.last)

#print axioms usable
#print axioms next
end Work

end
end GapStudy.ThreeSort.Local.Arith.Moves
