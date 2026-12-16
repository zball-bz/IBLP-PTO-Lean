import PanelGrow.Run

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Read a family in order. All incoming pivot and centre addresses
refer to the older marked path. The final centre need not be usable
for the next step when the last row is only being eliminated. -/
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

structure Flight (A : World) (s x m : A.N) : Prop where
  scene : Scene A s x (m+1)
  live : Live A s
  base : Work A s (laterRow A s x 0)
  openAt : start A s (head A (laterRow A s x 0))
  step : ∀ i, i<m → NextRow A (laterRow A s x i) (laterRow A s x (i+1)) (nxt A s+i)
  edges : ∀ i, i≤m → edge A s (pivot A (laterRow A s x i)) (center A (laterRow A s x i))
  cont : ∀ i, i<m → ¬start A s (center A (laterRow A s x i))

theorem Flight_iff {A : World} {s x m : A.N} : Flight A s x m ↔
    (Scene A s x (m+1)) ∧
    (Live A s) ∧
    (Work A s (laterRow A s x 0)) ∧
    (start A s (head A (laterRow A s x 0))) ∧
    (∀ i, i<m → NextRow A (laterRow A s x i) (laterRow A s x (i+1)) (nxt A s+i)) ∧
    (∀ i, i≤m → edge A s (pivot A (laterRow A s x i)) (center A (laterRow A s x i))) ∧
    (∀ i, i<m → ¬start A s (center A (laterRow A s x i))) := by
  constructor
  · intro t;exact ⟨t.scene,t.live,t.base,t.openAt,t.step,t.edges,t.cont⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6⟩

theorem Flight_def {Γ : Context} {s x m : Value Γ} (h0 : Term Γ s) (h1 : Term Γ x) (h2 : Term Γ m) :
    Def Γ (fun A ctx => Flight A (s A ctx) (x A ctx) (m A ctx)) := by
  simp only [Flight_iff]
  route_form


theorem chain_existing (a : Live A s) (n : on A s i) (x j : A.N) :
    Identical A s (chain A s x j) i :=
  (chain_base a.2.2.canonical _ _).before _ (a.1.stem.below n)

theorem chain_edge (a : Live A s) (e : edge A s i j) (x n : A.N) :
    edge A (chain A s x n) i j :=
  ((chain_base a.2.2.canonical _ _).common (a.1.stem.below e.right)).edges e le_rfl

theorem chain_after (a : Live A s) (h : Scene A s x (m+1)) (l : i≤m) :
    Reach A (pile A (chain A s x i) (laterRow A s x i)) := by
  rw [←chain_line a.2.2.canonical]
  exact scene_reach h (add_le_add_left l _)

theorem flight_stage (A : World) (s x m i : A.N) :
    Flight A s x m → i≤m →
      Live A (chain A s x i) ∧ Work A (chain A s x i) (laterRow A s x i) ∧
      head A (laterRow A s x i)=head A (laterRow A s x 0) ∧
      minPt A (laterRow A s x i)=minPt A (laterRow A s x 0) := by
  refine strong3 (F:=fun A s x m i => Flight A s x m → i≤m →
      Live A (chain A s x i) ∧ Work A (chain A s x i) (laterRow A s x i) ∧
      head A (laterRow A s x i)=head A (laterRow A s x 0) ∧
      minPt A (laterRow A s x i)=minPt A (laterRow A s x 0))
    (by intros;route_form) A s x m ?_ i
  intro i ih f b
  rcases zero_or_next i with rfl|⟨j,rfl⟩
  · rw [chain_zero];exact ⟨f.live,f.base,rfl,rfl⟩
  rw [←add_one] at b ⊢
  have l := succ_le.mp b
  obtain ⟨p,u,headEq,leftEq⟩ := ih _ (succ_gt j) f l.le
  have q := f.step _ l
  have z := (f.edges _ l.le).right
  have v : Liftable A (chain A s x j) (laterRow A s x j) :=
    ⟨u,p,by rw [headEq];exact ((chain_existing f.live f.base.imageHead x j).start
      f.base.imageHead).mp f.openAt,
      mt ((chain_existing f.live z x j).start z).mpr (f.cont j l)⟩
  have r := f.edges (j+1) b
  rw [q.pivot_eq] at r
  have e := chain_edge f.live r x j
  have a : NextRow A (laterRow A s x j) (laterRow A s x (j+1)) (nxt A (chain A s x j)) := by
    rw [chain_at f.live.2.2.canonical];exact q
  have t := chain_after f.live f.scene b
  rw [chain_step f.live.2.2.canonical] at t ⊢
  exact ⟨v.attached,v.writes.advance u a p.1 e v.cont v.attached.1.stem t,
    q.first.trans headEq,q.left.trans leftEq⟩


namespace Flight
variable (d : Flight A s x m)
include d

theorem stage (l : i≤m) :
    Live A (chain A s x i) ∧ Work A (chain A s x i) (laterRow A s x i) :=
  let h := flight_stage _ _ _ _ _ d l
  ⟨h.1,h.2.1⟩

theorem lift (l : i≤m) (c : ¬start A s (center A (laterRow A s x i))) :
    Liftable A (chain A s x i) (laterRow A s x i) := by
  obtain ⟨u,r,p,_⟩ := flight_stage _ _ _ _ _ d l
  have b := (d.edges _ l).right
  refine ⟨r,u,?_,mt ((chain_existing d.live b x i).start b).mpr c⟩
  rw [p]
  exact ((chain_existing d.live d.base.imageHead x i).start d.base.imageHead).mp d.openAt

theorem step_live (l : i<m) : Liftable A (chain A s x i) (laterRow A s x i) :=
  d.lift l.le (d.cont _ l)

theorem done (c : ¬start A s (center A (laterRow A s x m))) :
    Live A (chain A s x (m+1)) := by
  rw [chain_step d.live.2.2.canonical]
  exact (d.lift le_rfl c).attached

#print axioms lift
#print axioms done
end Flight

end
end GapStudy.ThreeSort.Local.Arith.Moves
