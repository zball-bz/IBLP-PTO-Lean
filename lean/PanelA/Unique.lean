import PanelA.Cover

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Uniqueness of the numerical reply, conditional on existence.
The recursion in this proof is over the target address. At the same
address the slot is determined before testing the outgoing link. -/
open scoped Classical
variable {A : World} {s k t u v i j x : A.N}

theorem first_difference (A : World) : ∀ t v, (∃ i, ¬Identical A t v i) →
    ∃ i, ¬Identical A t v i ∧ ∀ j, j < i → Identical A t v j := by
  apply Arith.transfer (P:=fun A => ∀ t v, (∃ i, ¬Identical A t v i) →
    ∃ i, ¬Identical A t v i ∧ ∀ j, j < i → Identical A t v j)
  · route_form
  intro t v h
  exact ⟨Nat.find h,Nat.find_spec h,fun _ r => of_not_not (Nat.find_min h ((lt_std ..).mp r))⟩

namespace Step
variable (a : Step A s k u t) (b : Step A s k u v)
include a b

theorem slot_agrees (z : on A s i) (l : P A k ≤ i) (w : j≤width A k s t i)
    (prev : ∀ y, y<φ A k i+j → Identical A t v y) :
    slot A t (φ A k i+j) = slot A v (φ A k i+j) ∧
      (start A t (φ A k i+j) ↔ start A v (φ A k i+j)) := by
  have p := a.reply.track
  have q := b.reply.track
  have h := p.high i z l
  have g := q.high i z l
  rcases (zero_bound A j).eq_or_lt with e|e
  · rw [←e,add_zero]
    exact ⟨h.slot.trans g.slot.symm,h.start.trans g.start.symm⟩
  have y : hot A s i := by
    apply Classical.byContradiction;intro t
    exact e.not_ge (w.trans_eq (width_cold t))
  have c := p.pass _ z l y
  have d := q.pass _ z l y
  have r := (physical_sides A _ _ _ _ a.reply.gate l
    (a.reply.src.1.stem.bounded _ z) (w.trans (p.distance z l))).1
  have m := (prev _ r).same_slot a.canonical b.canonical
  have e1 := c.new _ e w
  have e2 := d.new _ e (w.trans_eq (widths (p.raw_eq q)))
  exact ⟨e1.2.trans (m.trans e2.2.symm),iff_of_false e1.1 e2.1⟩

theorem local_eq (z : on A s i) (l : P A k ≤ i) (w : j≤width A k s t i)
    (prev : ∀ y, y<φ A k i+j → Identical A t v y) :
    Identical A t v (φ A k i+j) := by
  have p := a.reply.track
  have q := b.reply.track
  have d := widths (k:=k) (s:=s) (j:=i) (p.raw_eq q)
  have h := w.trans_eq d
  have e := a.slot_agrees b z l w prev
  refine ⟨iff_of_true (p.present z l w) (q.present z l h),fun _ => e.1,fun _ => e.2,?_,?_⟩
  · intro _
    by_cases x : hot A s i
    · rw [(p.pass _ z l x).active _ w,(q.pass _ z l x).active _ h]
      have t := (physical_sides A _ _ _ _ a.reply.gate l
        (a.reply.src.1.stem.bounded _ z) (w.trans (p.distance z l))).2
      rcases t.eq_or_lt with y|y
      · rw [y,e.1]
      rw [(prev _ y).same_slot a.canonical b.canonical]
    have r := le_antisymm (w.trans_eq (width_cold x)) (zero_bound _ _)
    rw [r,add_zero]
    exact iff_of_false (p.idle _ z l x) (q.idle _ z l x)
  intro _ h0
  have x : hot A s i := by
    apply Classical.byContradiction;intro y
    have r := le_antisymm (w.trans_eq (width_cold y)) (zero_bound _ _)
    rw [r,add_zero] at h0
    exact p.idle _ z l y h0
  have r := (p.pass _ z l x).head _ w h0
  have h1 : hot A v (φ A k i+j) := by
    have c := ((p.pass _ z l x).active _ w).mp h0
    apply ((q.pass _ z l x).active _ h).mpr
    have t := (physical_sides A _ _ _ _ a.reply.gate l
      (a.reply.src.1.stem.bounded _ z) (w.trans (p.distance z l))).2
    rcases t.eq_or_lt with y|y
    · rw [y] at c ⊢;rwa [←e.1]
    rwa [←(prev _ y).same_slot a.canonical b.canonical]
  have c := (q.pass _ z l x).head _ h h1
  rcases w.eq_or_lt with r0|r0
  · exact (r.2 r0).trans (c.2 (r0.trans d)).symm
  exact (r.1 r0).trans (c.1 (r0.trans_eq d)).symm

theorem same : Same A t v := by
  refine ⟨a.reply.track.raw_eq b.reply.track,a.reply.track.tip_eq b.reply.track,?_⟩
  by_contra! d
  obtain ⟨x,m,n⟩ := first_difference _ _ _ d
  apply m
  rcases lt_or_ge x (φ A k (P A k)) with r|r
  · exact a.common b r
  by_cases z : on A t x
  · obtain ⟨i,j,p,q,w,rfl⟩ := a.reply.locate r z
    exact a.local_eq b p q w n
  exact Identical.silent z (mt (b.reply.high_on a.reply r) z)

theorem unique : t=v := a.canonical.ext b.canonical (a.same b)

#print axioms unique
end Step

end
end GapStudy.ThreeSort.Local.Arith.Moves
