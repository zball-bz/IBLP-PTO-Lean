import PanelStair.Join

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
variable {a : A.N}

/-- The same price-position is assigned to every mark strictly
after a on this segment. Only the nonzero slots are needed here. -/
def AllBlue (A : World) (s a : A.N) := ∀ x, on A s x → a<x → slot A s x≠0
theorem AllBlue_def {Γ : Context} {s a : Value Γ} (h0 : Term Γ s) (h1 : Term Γ a) :
    Def Γ (fun A ctx => AllBlue A (s A ctx) (a A ctx)) := by
  unfold AllBlue
  route_form

structure ASeat (A : World) (s a u m x : A.N) : Prop where
  stair : Stair A s a u m x
  live : Live A s
  last : slot A s (tip A s)=0
  cold : ¬hot A s (tip A s)
  startAt : start A s a
  one : slot A s u=1
  cont : shut A s a (tip A s)

theorem ASeat_iff {A : World} {s a u m x : A.N} : ASeat A s a u m x ↔
    (Stair A s a u m x) ∧
    (Live A s) ∧
    (slot A s (tip A s)=0) ∧
    (¬hot A s (tip A s)) ∧
    (start A s a) ∧
    (slot A s u=1) ∧
    (shut A s a (tip A s)) := by
  constructor
  · intro t;exact ⟨t.stair,t.live,t.last,t.cold,t.startAt,t.one,t.cont⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6⟩

theorem ASeat_def {Γ : Context} {s a u m x : Value Γ} (h0 : Term Γ s) (h1 : Term Γ a) (h2 : Term Γ u) (h3 : Term Γ m) (h4 : Term Γ x) :
    Def Γ (fun A ctx => ASeat A (s A ctx) (a A ctx) (u A ctx) (m A ctx) (x A ctx)) := by
  simp only [ASeat_iff]
  route_form

structure BSeat (A : World) (s a u m x : A.N) : Prop where
  stair : Stair A s a u m x
  live : Live A s
  cold : ¬hot A s (tip A s)
  zero : slot A s a=0
  closed : ¬start A s a
  blue : AllBlue A s a

theorem BSeat_iff {A : World} {s a u m x : A.N} : BSeat A s a u m x ↔
    (Stair A s a u m x) ∧
    (Live A s) ∧
    (¬hot A s (tip A s)) ∧
    (slot A s a=0) ∧
    (¬start A s a) ∧
    (AllBlue A s a) := by
  constructor
  · intro t;exact ⟨t.stair,t.live,t.cold,t.zero,t.closed,t.blue⟩
  rintro ⟨v0,v1,v2,v3,v4,v5⟩
  exact ⟨v0,v1,v2,v3,v4,v5⟩

theorem BSeat_def {Γ : Context} {s a u m x : Value Γ} (h0 : Term Γ s) (h1 : Term Γ a) (h2 : Term Γ u) (h3 : Term Γ m) (h4 : Term Γ x) :
    Def Γ (fun A ctx => BSeat A (s A ctx) (a A ctx) (u A ctx) (m A ctx) (x A ctx)) := by
  simp only [BSeat_iff]
  route_form


theorem AllBlue.cont (g : AllBlue A s a) (w0 : Stem A s) : shut A s a (tip A s) :=
  fun i h l _ v => g i h l (w0.begins _ h v)

theorem AllBlue.next (g : AllBlue A s a) (w0 : Stem A s) (b : a<y)
    (d : edge A s x y) : slot A s y=slot A s x+1 := by
  rw [add_one]
  exact (w0.follow _ _ d).resolve_left (g y d.right b)

namespace BSeat
variable (d : BSeat A s a u m x)
include d
theorem one : slot A s u=1 := by
  rw [d.blue.next d.live.1.stem d.stair.firstEdge.lt d.stair.firstEdge,d.zero,zero_add]

theorem high : slot A s (tip A s)≠0 := d.blue _ d.live.1.stem.top
  (d.stair.firstEdge.lt.trans (d.stair.less d.live.1.stem))
theorem cont : shut A s a (tip A s) := d.blue.cont d.live.1.stem
end BSeat

theorem seat_cost (A : World) (s a u m x i : A.N) :
    BSeat A s a u m x → i≤m →
      slot A s (pivot A (laterRow A s x i))=i+1 ∧
      slot A s (center A (laterRow A s x i))=i+1+1 := by
  refine strong5 (F:=fun A s a u m x i => BSeat A s a u m x → i≤m →
      slot A s (pivot A (laterRow A s x i))=i+1 ∧
      slot A s (center A (laterRow A s x i))=i+1+1)
    (by intros;route_form) A s a u m x ?_ i
  intro i ih d l
  have g := d.stair
  have r := g.central i l
  have v := d.blue.next d.live.1.stem (g.after d.live.1.stem l) r
  suffices p : slot A s (pivot A (laterRow A s x i))=i+1 from
    ⟨p,by rw [v,p]⟩
  rcases zero_or_next i with rfl|⟨i,rfl⟩
  · rw [g.beginAt.piv,d.one,zero_add]
  have n := (next_le ..).mp l
  rw [←add_one,(g.steps i n).1.pivot_eq]
  exact (ih i (succ_gt _) d n.le).2


theorem BSeat.tip_cost (d : BSeat A s a u m x) : slot A s (tip A s)=m+1+1 := by
  rw [←d.stair.endAt]
  exact (seat_cost _ _ _ _ _ _ _ d le_rfl).2

theorem allBlue_moved (A : World) (s k t a i : A.N) :
    Receipt A s k t → Blue A s k t → AllBlue A s a →
      on A s a → on A s i → a ≤ i →
      ∀ y, on A t y → φ A k a<y → y≤φ A k i → slot A t y≠0 := by
  refine strong4 (F:=fun A s k t a i => Receipt A s k t → Blue A s k t → AllBlue A s a →
      on A s a → on A s i → a ≤ i →
      ∀ y, on A t y → φ A k a<y → y≤φ A k i → slot A t y≠0)
    (by intros;route_form) A s k t a ?_ i
  intro i ih d b e n h l y m p u
  rcases l.eq_or_lt with eq|l
  · exact (p.not_ge (u.trans_eq (congrArg _ eq.symm))).elim
  have f := d.src.1.stem.parent i h ((zero_bound _ _).trans_lt l)
  have z := d.single f (b i h ((zero_bound _ _).trans_lt l) (e _ h l))
  rcases u.eq_or_lt with eq|u
  · rw [eq,(d.icon h).slot];exact e _ h l
  exact ih _ f.lt d b e n f.left (d.src.1.stem.tight _ _ _ f n l) y m p
    (d.out.1.stem.tight _ _ _ z m u)


theorem Survey.allBlue (d : Survey A k s t a u m x) (c : AllBlue A s a) :
    AllBlue A t (φ A k a) := by
  have p := d.stair.firstEdge.left
  have g := d.got.src.1.stem
  exact fun y n p0 => allBlue_moved _ _ _ _ _ _ d.got d.blue c p g.top (g.max _ p)
    y n p0 ((d.got.out.1.stem.max _ n).trans_eq d.endAt)

theorem ASeat.receive (d : ASeat A s a u m x) (g : Survey A k s t a u m x) :
    ASeat A t (φ A k a) (φ A k u) (seatSize A k s t m) (seatTable A k s m) :=
  ⟨g.moved,g.got.out,g.endSlot.trans d.last,g.quiet,
    (g.got.icon d.stair.firstEdge.left).start.mpr d.startAt,
    (g.got.icon d.stair.firstEdge.right).slot.trans d.one,g.continues d.cont⟩

theorem BSeat.receive (d : BSeat A s a u m x) (g : Survey A k s t a u m x) :
    BSeat A t (φ A k a) (φ A k u) (seatSize A k s t m) (seatTable A k s m) :=
  ⟨g.moved,g.got.out,g.quiet,(g.got.icon d.stair.firstEdge.left).slot.trans d.zero,
    mt (g.got.icon d.stair.firstEdge.left).start.mp d.closed,g.allBlue d.blue⟩

/-- A flat seat cannot grow. This is where a finite reflection budget
for the B case survives any number of arbitrary trial replies. -/
theorem BSeat.same_length (d : BSeat A s a u m x) (g : Survey A k s t a u m x) :
    seatSize A k s t m=m :=
  add_right_cancel (add_right_cancel
    ((d.receive g).tip_cost.symm.trans (g.endSlot.trans d.tip_cost)))

#print axioms BSeat.same_length
#print axioms ASeat.receive

end
end GapStudy.ThreeSort.Local.Arith.Moves
