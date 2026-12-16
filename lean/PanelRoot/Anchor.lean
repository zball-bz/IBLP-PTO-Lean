import PanelRoot.Initial

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Every emitted point after an anchor belongs to the same
blue segment. At an opening only the old tip is reused as the
first point of the new segment. -/
variable {A : World} {a s t x i j u m b : A.N}

theorem Anchor.extend (p : Anchor A s a) (h : Silent A s t) (b : slot A t (nxt A s)≠0) :
    Anchor A t a := by
  have v := h.tack
  have k := h.src.1.stem
  have r := p.marked
  have w := v.node k r
  refine ⟨h.ready,w.on.mp r,(w.slot r).symm.trans p.zero,mt (w.start r).mpr p.closed,?_,
    by rw [v.endAt];exact h.idle⟩
  intro i e l
  rcases v.marked _ e with e|rfl
  · rw [←(v.node k e).slot e]
    exact p.blue _ e l
  exact b

theorem Anchor.top (w : Live A s) (e : slot A s (tip A s)=0) (g : ¬start A s (tip A s))
    (y : ¬hot A s (tip A s)) : Anchor A s (tip A s) :=
  ⟨w,w.1.stem.top,e,g,fun _ m h => ((w.1.stem.max _ m).not_gt h).elim,y⟩

theorem Anchor.seal (p : Anchor A s a) (d : Stair A s b u m x) :
    Anchor A (sealedAt A s x) a := by
  apply p.extend (d.silent p.live p.cold)
  rw [d.written.slot]
  exact ((zero_bound _ _).trans_lt (lt_succ.mpr le_rfl)).ne'

theorem Anchor.restart (p : Anchor A s a) (e : slot A s (tip A s)≠0) :
    Anchor A (promoted A s 0) (tip A s) := by
  have v := p.live.1.stem
  have u := (promoted_prune v (o:=0) (.inl e)).live p.live
  have f := promoted_data v 0
  have y := f.endAt
  have m := Anchor.top u (by rw [f.tip];exact y.slot)
    (by rw [f.tip];exact fun g => y.start.mp g rfl)
    (by rw [f.tip];exact fun g => y.hot.mp g rfl)
  rwa [f.tip] at m

theorem open_anchor (A : World) (s a m x i : A.N) :
    OpenRows A s a m x → i≤m+1 → Anchor A (opening A s x i) (tip A s) := by
  refine strong4 (F:=fun A s a m x i => OpenRows A s a m x → i≤m+1 → Anchor A (opening A s x i) (tip A s))
    (by intros;route_form) A s a m x ?_ i
  intro i ih d l
  rcases zero_or_next i with rfl|⟨j,rfl⟩
  · rw [opening,chain_zero];exact d.anchor.restart d.movable
  rw [←add_one] at l ⊢
  have r := (add_le_add_iff_right _).mp l
  have p := ih _ (succ_gt j) d (r.trans le_self_add)
  have h := (d.index r).2.2
  refine p.extend h ?_
  have z := ((d.index r).2.1.writes (d.index r).1).slot_eq
  rw [opening,chain_step d.flight.live.2.2.canonical,z,d.pivot_cost r]
  exact ((zero_bound _ _).trans_lt (lt_succ.mpr le_rfl)).ne'

theorem Build.anchor {r h : ℕ} (f : Build A r h a s) : Anchor A s a := by
  induction f with
  | first =>
    have b := initial_seat A
    have e : ¬start A (platform A) (tip A (platform A)) :=
      b.cont _ b.live.1.stem.top ((pos_one A).trans (b.stair.less b.live.1.stem)) le_rfl
    exact (Anchor.top b.live b.last e b.cold).seal b.stair
  | long _ _ p _ ih =>
    apply ih.extend p.silent
    rw [tripled,(added p.live _ _ _ _ _).slot]
    exact ((pos_one A).trans_le le_self_add).ne'
  | «seal» _ _ _ p ih => exact ih.seal p.stair
  | openRows _ _ _ p _ => exact open_anchor _ _ _ _ _ _ p le_rfl

#print axioms Build.anchor

end
end GapStudy.ThreeSort.Local.Arith.Moves
