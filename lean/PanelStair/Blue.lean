import PanelStair.Reread

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! The B case only advances through nonterminal blue edges.
All boards before the current row remain live and have a work row.
At the very last row, obtaining its good-state judgement is enough. -/
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
variable {a : A.N}

structure BlueFlight (A : World) (s x m : A.N) : Prop where
  scene : Scene A s x (m+1)
  live : Live A s
  base : Work A s (laterRow A s x 0)
  step : ∀ i, i<m → NextRow A (laterRow A s x i) (laterRow A s x (i+1)) (nxt A s+i)
  edges : ∀ i, i≤m → edge A s (pivot A (laterRow A s x i)) (center A (laterRow A s x i))
  blue : ∀ i, i<m → slot A s (center A (laterRow A s x i))≠0
  cont : ∀ i, i<m → ¬start A s (center A (laterRow A s x i))

theorem BlueFlight_iff {A : World} {s x m : A.N} : BlueFlight A s x m ↔
    (Scene A s x (m+1)) ∧
    (Live A s) ∧
    (Work A s (laterRow A s x 0)) ∧
    (∀ i, i<m → NextRow A (laterRow A s x i) (laterRow A s x (i+1)) (nxt A s+i)) ∧
    (∀ i, i≤m → edge A s (pivot A (laterRow A s x i)) (center A (laterRow A s x i))) ∧
    (∀ i, i<m → slot A s (center A (laterRow A s x i))≠0) ∧
    (∀ i, i<m → ¬start A s (center A (laterRow A s x i))) := by
  constructor
  · intro t;exact ⟨t.scene,t.live,t.base,t.step,t.edges,t.blue,t.cont⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6⟩

theorem BlueFlight_def {Γ : Context} {s x m : Value Γ} (h0 : Term Γ s) (h1 : Term Γ x) (h2 : Term Γ m) :
    Def Γ (fun A ctx => BlueFlight A (s A ctx) (x A ctx) (m A ctx)) := by
  simp only [BlueFlight_iff]
  route_form

theorem BSeat.flight (d : BSeat A s a u m x) : BlueFlight A (promoted A s 0) x m := by
  have f := d.reading
  have p := f.shifted
  refine ⟨p.scene,f.route,f.first,fun _ l => (p.steps _ l).1,p.central,?_,fun _ l => f.inside l⟩
  intro i l
  have g := (d.stair.central i l.le).right
  rw [f.line_eq,(f.old g (d.stair.earlier d.live.1.stem l)).1]
  exact d.blue _ g (d.stair.after d.live.1.stem l.le)

theorem BlueFlight.cool (d : BlueFlight A s x m) (l : i<m) :
    slot A (chain A s x i) (center A (laterRow A s x i))≠0 :=
  let h := (d.edges i l.le).right
  mt (fun a => ((chain_existing d.live h x i).slot h).trans a) (d.blue i l)

theorem blue_stage (A : World) (s x m i : A.N) :
    BlueFlight A s x m → i≤m →
      Live A (chain A s x i) ∧ Work A (chain A s x i) (laterRow A s x i) := by
  refine strong3 (F:=fun A s x m i => BlueFlight A s x m → i≤m →
      Live A (chain A s x i) ∧ Work A (chain A s x i) (laterRow A s x i))
    (by intros;route_form) A s x m ?_ i
  intro i ih f b
  rcases zero_or_next i with rfl|⟨j,rfl⟩
  · rw [chain_zero];exact ⟨f.live,f.base⟩
  rw [←add_one] at b ⊢
  have l := succ_le.mp b
  obtain ⟨p,u⟩ := ih _ (succ_gt j) f l.le
  have q := f.step _ l
  have z := (f.edges _ l.le).right
  have c := mt ((chain_existing f.live z x j).start z).mpr (f.cont j l)
  have live := (u.silent p (f.cool l)).ready
  have r := f.edges (j+1) b
  rw [q.pivot_eq] at r
  have e := chain_edge f.live r x j
  have a : NextRow A (laterRow A s x j) (laterRow A s x (j+1)) (nxt A (chain A s x j)) := by
    rw [chain_at f.live.2.2.canonical];exact q
  have t := chain_after f.live f.scene b
  rw [chain_step f.live.2.2.canonical] at t ⊢
  exact ⟨live,(u.writes p).advance u a p.1 e c live.1.stem t⟩


theorem BlueFlight.stage (d : BlueFlight A s x m) (l : i≤m) :
    Live A (chain A s x i) ∧ Work A (chain A s x i) (laterRow A s x i) :=
  blue_stage _ _ _ _ _ d l

abbrev opening (A : World) (s x i : A.N) := chain A (promoted A s 0) x i
theorem opening_def {Γ : Context} {s x i : Value Γ} (h0 : Term Γ s) (h1 : Term Γ x) (h2 : Term Γ i) :
    Term Γ (fun A ctx => opening A (s A ctx) (x A ctx) (i A ctx)) := by
  unfold opening
  route_form


namespace BSeat
variable (d : BSeat A s a u m x)
local notation "R" => promoted A s 0
local notation "B" => opening A s x
include d

theorem pivotSlot (l : i≤m) :
    slot A ((B) i) (pivot A (laterRow A R x i))=i+1 := by
  have b := (d.reading.shifted.central i l).left
  have u := (d.stair.central i l).left
  rw [opening,←(chain_existing d.flight.live b x i).slot b,d.reading.line_eq,
    (d.reading.old u (d.stair.before d.live.1.stem l)).1]
  exact (seat_cost _ _ _ _ _ _ _ d l).1

theorem centerSlot (l : i<m) :
    slot A ((B) i) (center A (laterRow A R x i))=i+1+1 := by
  have b := (d.reading.shifted.central i l.le).right
  have u := (d.stair.central i l.le).right
  rw [opening,←(chain_existing d.flight.live b x i).slot b,d.reading.line_eq,
    (d.reading.old u (d.stair.earlier d.live.1.stem l)).1]
  exact (seat_cost _ _ _ _ _ _ _ d l.le).2

theorem partial_stage (l : i≤m) :
    Live A ((B) i) ∧ Work A ((B) i) (laterRow A R x i) := d.flight.stage l

theorem paid (l : i≤m) : slot A ((B) i) (tip A ((B) i))=i ∧ ¬hot A ((B) i) (tip A ((B) i)) := by
  rcases zero_or_next i with rfl|⟨i,rfl⟩
  · change slot A (chain A R x 0) (tip A (chain A R x 0))=0 ∧
      ¬hot A (chain A R x 0) (tip A (chain A R x 0))
    rw [chain_zero,d.reading.facts.tip]
    exact ⟨d.reading.facts.endAt.slot,fun h => d.reading.facts.endAt.hot.mp h rfl⟩
  have h := (next_le ..).mp l
  obtain ⟨v,g⟩ := d.flight.stage h.le
  have e := g.writes v
  have t := g.silent v (d.flight.cool h)
  rw [←add_one,opening,chain_step d.flight.live.2.2.canonical,e.tack.endAt]
  exact ⟨e.slot_eq.trans (d.pivotSlot h.le),t.idle⟩

#print axioms paid
#print axioms pivotSlot
end BSeat

end
end GapStudy.ThreeSort.Local.Arith.Moves
