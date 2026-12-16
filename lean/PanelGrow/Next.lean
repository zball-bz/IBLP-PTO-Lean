import PanelGrow.Stable

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! The successive row test records all new cells as well as the
new star. Checkedness is inherited from the actual reachable table. -/
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

structure NextRow (A : World) (r u n : A.N) : Prop where
  literalu : Literal A u
  large : Large A u
  pivot_eq : pivot A u=center A r
  left : minPt A u=minPt A r
  first : head A u=head A r
  last : father A u=n
  stars : ∀ z, tagged A u z ↔ tagged A r z ∨ z=n
  cells : ∀ x y z, Cell A u x y z ↔ Cell A r x y z ∨ x=pivot A r ∧ y=center A r ∧ z=n

theorem NextRow_iff {A : World} {r u n : A.N} : NextRow A r u n ↔
    (Literal A u) ∧
    (Large A u) ∧
    (pivot A u=center A r) ∧
    (minPt A u=minPt A r) ∧
    (head A u=head A r) ∧
    (father A u=n) ∧
    (∀ z, tagged A u z ↔ tagged A r z ∨ z=n) ∧
    (∀ x y z, Cell A u x y z ↔ Cell A r x y z ∨ x=pivot A r ∧ y=center A r ∧ z=n) := by
  constructor
  · intro t;exact ⟨t.literalu,t.large,t.pivot_eq,t.left,t.first,t.last,t.stars,t.cells⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩

theorem NextRow_def {Γ : Context} {r u n : Value Γ} (h0 : Term Γ r) (h1 : Term Γ u) (h2 : Term Γ n) :
    Def Γ (fun A ctx => NextRow A (r A ctx) (u A ctx) (n A ctx)) := by
  simp only [NextRow_iff]
  route_form


theorem NextRow.extra (a : NextRow A r u n) :
    Cell A u (pivot A r) (center A r) n := (a.cells ..).mpr (.inr ⟨rfl,rfl,rfl⟩)

namespace Exit
variable (d : Work A s r) (a : Exit A s r t) (g : NextRow A r u (nxt A s))
    (w0 : Route A s)
include d a g w0

theorem fresh_twins (e : Cell A u x y z) : Icon A t t x z := by
  have p := a.tack
  have w := w0.stem
  rcases (g.cells _ _ _).mp e with h|⟨rfl,rfl,rfl⟩
  · have v := d.twin _ _ _ h
    have l := (d.arrows _ _ _ h).left
    have r := p.node w v.marked
    have b := p.node w l
    exact ⟨r.on.mp v.marked,(r.slot v.marked).symm.trans (v.slot.trans (b.slot l)),
      (r.start v.marked).symm.trans (v.start.trans (b.start l))⟩
  have n := d.shutL _ d.cut d.form.lt le_rfl
  have q := p.node w d.cut
  exact ⟨a.stamp.installed,a.slot_eq.trans (q.slot d.cut),
    iff_of_false a.cont (mt (q.start d.cut).mpr n)⟩

theorem fresh_heat (e : Cell A u x y z) (v : slot A t y=0) :
    tagged A u z ∧ Ray A t y y z := by
  have p := a.tack
  have w := w0.stem
  rw [g.stars]
  rcases (g.cells _ _ _).mp e with h|⟨rfl,rfl,rfl⟩
  · have m := (d.arrows _ _ _ h).right
    have z0 := ((p.node w m).slot m).trans v
    obtain ⟨b,q⟩ := d.red _ _ _ h z0
    exact ⟨.inl b,p.early.ray w0 q (w.below q.active.1)⟩
  have m := d.central.right
  have z := a.burns.mpr (((p.node w m).slot m).trans v)
  exact ⟨.inr rfl,Ray.one a.stamp.installed z (a.fires z).ge
    (congrArg _ (a.content d.form.1))⟩

theorem advance (e : edge A s (center A r) (center A u)) (v : ¬start A s (center A r))
    (w : Stem A t) (ok : Reach A (pile A t u)) : Work A t u := by
  have p := a.tack
  have z := w0.stem
  have j := d.central
  refine ⟨⟨g.literalu,ok,g.large⟩,?_,?_,g.last.trans p.endAt.symm,?_,?_,?_,?_,?_,
    fun _ _ _ h => a.fresh_twins d g w0 h,fun _ _ _ h => a.fresh_heat d g w0 h⟩
  · intro x y z' c
    rcases (g.cells _ _ _).mp c with c|⟨rfl,rfl,rfl⟩
    · exact p.keep z (d.arrows _ _ _ c)
    exact p.keep z j
  · rw [g.pivot_eq];exact p.keep z e
  · rw [g.left,←(p.node z d.first).slot d.first,d.zero]
  · rw [g.left,g.pivot_eq]
    exact p.early.shut (z.below j.right) (d.shutL.join (shut.single z j v))
  · rw [g.first,p.endAt]
    exact (p.early.shut (z.below z.top) d.shutR).join (shut.single w p.last a.cont)
  · rw [g.left,g.first,←(p.node z d.first).start d.first]
    exact fun o => p.early.shut (z.below d.imageHead) (d.bridge o)
  rw [p.endAt,g.pivot_eq];exact a.fires

#print axioms advance
end Exit

end
end GapStudy.ThreeSort.Local.Arith.Moves
