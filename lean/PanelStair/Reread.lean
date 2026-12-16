import PanelStair.Start

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
variable {a o : A.N}
structure Reading (A : World) (s a u m x o : A.N) : Prop where
  stair : Stair A s a u m x
  live : Live A s
  cold : ¬hot A s (tip A s)
  one : slot A s u=1
  zero : slot A s a=0
  flag : start A s a ↔ o≠0
  cont : shut A s a (tip A s)
  may : slot A s (tip A s)≠0 ∨ o≠0

theorem Reading_iff {A : World} {s a u m x o : A.N} : Reading A s a u m x o ↔
    (Stair A s a u m x) ∧
    (Live A s) ∧
    (¬hot A s (tip A s)) ∧
    (slot A s u=1) ∧
    (slot A s a=0) ∧
    (start A s a ↔ o≠0) ∧
    (shut A s a (tip A s)) ∧
    (slot A s (tip A s)≠0 ∨ o≠0) := by
  constructor
  · intro t;exact ⟨t.stair,t.live,t.cold,t.one,t.zero,t.flag,t.cont,t.may⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩

theorem Reading_def {Γ : Context} {s a u m x o : Value Γ} (h0 : Term Γ s) (h1 : Term Γ a) (h2 : Term Γ u) (h3 : Term Γ m) (h4 : Term Γ x) (h5 : Term Γ o) :
    Def Γ (fun A ctx => Reading A (s A ctx) (a A ctx) (u A ctx) (m A ctx) (x A ctx) (o A ctx)) := by
  simp only [Reading_iff]
  route_form


theorem ASeat.reading (d : ASeat A s a u m x) : Reading A s a u m x 1 :=
  ⟨d.stair,d.live,d.cold,d.one,d.live.1.stem.begins _ d.stair.firstEdge.left d.startAt,
    iff_of_true d.startAt (pos_one A).ne',d.cont,.inr (pos_one A).ne'⟩
theorem BSeat.reading (d : BSeat A s a u m x) : Reading A s a u m x 0 :=
  ⟨d.stair,d.live,d.cold,d.one,d.zero,iff_of_false d.closed (not_not_intro rfl),d.cont,.inl d.high⟩

namespace Reading
variable (d : Reading A s a u m x o)
local notation "T" => promoted A s o
include d

theorem prune : Prune A s T := promoted_prune d.live.1.stem d.may
theorem facts : Edited A s (tip A s) 0 o 0 0 T := promoted_data d.live.1.stem o
theorem route : Live A T := d.prune.live d.live
theorem shifted : Stair A T a u m x := d.stair.retarget d.live d.prune d.facts.tip

theorem addr : nxt A T=nxt A s := by rw [nxt,nxt,d.facts.rows]
theorem line_eq (i) : laterRow A T x i=laterRow A s x i := by rw [laterRow,d.addr]
theorem old (t : on A s i) (l : i<tip A s) :
    slot A T i=slot A s i ∧ (start A T i ↔ start A s i) :=
  let b := d.facts.early _ l
  ⟨(b.slot t).symm,(b.start t).symm⟩

theorem start_eq : start A T a ↔ o≠0 :=
  (d.old d.stair.firstEdge.left
    (d.stair.firstEdge.lt.trans (d.stair.less d.live.1.stem))).2.trans d.flag

theorem first : Work A T (laterRow A T x 0) := by
  have r := d.stair.firstEdge
  have q := d.stair.less d.live.1.stem
  have u0 := (d.old r.right q).1.trans d.one
  have a0 := (d.old r.left (r.lt.trans q)).1.trans d.zero
  apply d.shifted.work d.route a0 u0
  · rw [d.facts.tip,d.facts.endAt.start,d.start_eq]
  · rw [d.facts.tip];exact fun z => d.facts.endAt.hot.mp z rfl
  · intro p j h e b v
    rw [d.facts.tip] at b
    rcases b.eq_or_lt with eq|l
    · rw [eq] at v;exact p (d.start_eq.mpr (d.facts.endAt.start.mp v))
    have g := d.prune.sub h
    exact d.cont j g e l.le (((d.old g l).2).mp v)
  rw [d.facts.tip];exact d.facts.endAt.slot

theorem inside (l : i<m) : ¬start A T (center A (laterRow A T x i)) := by
  rw [d.line_eq]
  have h := (d.stair.central _ l.le).right
  exact mt (d.old h (d.stair.earlier d.live.1.stem l)).2.mp
    (d.cont _ h (d.stair.after d.live.1.stem l.le) (d.live.1.stem.max _ h))

end Reading

theorem ASeat.flight (d : ASeat A s a u m x) : Flight A (promoted A s 1) x m := by
  have f := d.reading
  have p := f.shifted
  refine ⟨p.scene,f.route,f.first,?_,fun _ l => (p.steps _ l).1,p.central,fun _ l => f.inside l⟩
  rw [p.beginAt.first,f.facts.tip]
  exact f.facts.endAt.start.mpr (pos_one A).ne'

#print axioms ASeat.flight

end
end GapStudy.ThreeSort.Local.Arith.Moves
