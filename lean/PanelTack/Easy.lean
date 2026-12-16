import PanelTack.Plain

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
abbrev twoRow (A : World) (s : A.N) := two A (tip A s) (nxt A s)
abbrev threeRow (A : World) (s a : A.N) := three A a (tip A s) (nxt A s)
abbrev paired (A : World) (s : A.N) := addRow A s (twoRow A s) 1 0 0 0
abbrev tripled (A : World) (s a : A.N) := addRow A s (threeRow A s a) (1+1) 0 0 0
theorem twoRow_def {Γ : Context} {s : Value Γ} (h0 : Term Γ s) :
    Term Γ (fun A ctx => twoRow A (s A ctx)) := by
  unfold twoRow
  route_form

theorem threeRow_def {Γ : Context} {s a : Value Γ} (h0 : Term Γ s) (h1 : Term Γ a) :
    Term Γ (fun A ctx => threeRow A (s A ctx) (a A ctx)) := by
  unfold threeRow
  route_form

theorem paired_def {Γ : Context} {s : Value Γ} (h0 : Term Γ s) :
    Term Γ (fun A ctx => paired A (s A ctx)) := by
  unfold paired
  route_form

theorem tripled_def {Γ : Context} {s a : Value Γ} (h0 : Term Γ s) (h1 : Term Γ a) :
    Term Γ (fun A ctx => tripled A (s A ctx) (a A ctx)) := by
  unfold tripled
  route_form

structure PairRow (A : World) (s : A.N) : Prop where
  live : Live A s
  slot : slot A s (tip A s)=0
  cold : ¬hot A s (tip A s)
  reach : Reach A (append A (raw A s) (twoRow A s))

theorem PairRow_iff {A : World} {s : A.N} : PairRow A s ↔
    (Live A s) ∧
    (slot A s (tip A s)=0) ∧
    (¬hot A s (tip A s)) ∧
    (Reach A (append A (raw A s) (twoRow A s))) := by
  constructor
  · intro t;exact ⟨t.live,t.slot,t.cold,t.reach⟩
  rintro ⟨v0,v1,v2,v3⟩
  exact ⟨v0,v1,v2,v3⟩

theorem PairRow_def {Γ : Context} {s : Value Γ} (h0 : Term Γ s) :
    Def Γ (fun A ctx => PairRow A (s A ctx)) := by
  simp only [PairRow_iff]
  route_form

structure Triple (A : World) (s a : A.N) : Prop where
  live : Live A s
  slot : slot A s (tip A s)=1
  cold : ¬hot A s (tip A s)
  edge : edge A s a (tip A s)
  reach : Reach A (append A (raw A s) (threeRow A s a))

theorem Triple_iff {A : World} {s a : A.N} : Triple A s a ↔
    (Live A s) ∧
    (slot A s (tip A s)=1) ∧
    (¬hot A s (tip A s)) ∧
    (edge A s a (tip A s)) ∧
    (Reach A (append A (raw A s) (threeRow A s a))) := by
  constructor
  · intro t;exact ⟨t.live,t.slot,t.cold,t.edge,t.reach⟩
  rintro ⟨v0,v1,v2,v3,v4⟩
  exact ⟨v0,v1,v2,v3,v4⟩

theorem Triple_def {Γ : Context} {s a : Value Γ} (h0 : Term Γ s) (h1 : Term Γ a) :
    Def Γ (fun A ctx => Triple A (s A ctx) (a A ctx)) := by
  simp only [Triple_iff]
  route_form


theorem Gate.more (g : Gate A k t) {o h} (a : Written A s (append A (raw A s) x) n o h r t) :
    nxt A s<size A (X A k) := by
  have b := g.limit
  rwa [a.rows,append_size] at b

namespace PairRow
variable (d : PairRow A s)
include d
theorem silent : Silent A s (paired A s) := by
  have e := two_read A (tip A s) (nxt A s)
  apply full_refs d.live e.1 d.reach e.2.2.2.1
  · intro i h l
    rcases (two_member ..).mp h with rfl|rfl
    · exact d.live.1.stem.top
    exact (l.false).elim
  · right;rw [d.slot];rfl
  · exact fun u => (u rfl).elim
  exact fun h => (d.cold h).elim

theorem advance (g : Gate A k (paired A s)) (p : Receipt A s k t) :
    done A k (size A (append A (raw A s) (twoRow A s)))=append A (raw A t) (twoRow A t) := by
  have w := added d.live (twoRow A s) 1 0 0 0
  have y := g.atFirst w (two_read ..).1
  rw [append_size]
  have a := plain_two A k (nxt A s) (tip A s) p.verified p.cap (g.more w) y
  rw [←p.rows,←p.endLine,←p.cold d.cold] at a
  exact a

theorem receive (g : Gate A k (paired A s)) (p : Receipt A s k t) : PairRow A t := by
  have w := added d.live (twoRow A s) 1 0 0 0
  refine ⟨p.out,?_,mt p.tipHot.mp d.cold,?_⟩
  · rw [p.cold d.cold];exact (p.icon d.live.1.stem.top).slot.trans d.slot
  rw [←d.advance g p,append_size]
  exact p.verified.done p.cap (g.more w)

theorem step (g : Gate A k (paired A s)) (p : Receipt A s k t)
    (m : Supply A k (paired A s) u) (b : LowCopy A k s u t) :
    Step A (paired A s) k u (paired A t) := by
  have a := d.receive g p
  exact copied_silent d.silent a.silent (added d.live _ _ _ _ _) (added a.live _ _ _ _ _)
    p g m b (d.advance g p)

#print axioms step
end PairRow

namespace Triple
variable {a : A.N} (d : Triple A s a)
include d
theorem silent : Silent A s (tripled A s a) := by
  have e := three_read A a (tip A s) (nxt A s)
  apply full_refs d.live e.1 d.reach e.2.2.2.1
  · intro i h l
    rcases (three_member ..).mp h with rfl|rfl|rfl
    · exact d.edge.left
    · exact d.live.1.stem.top
    exact (l.false).elim
  · right;rw [d.slot,add_one]
  · exact fun u => (u rfl).elim
  exact fun h => (d.cold h).elim

theorem advance (g : Gate A k (tripled A s a)) (p : Receipt A s k t) :
    done A k (size A (append A (raw A s) (threeRow A s a)))=
      append A (raw A t) (threeRow A t (φ A k a)) := by
  have w := added d.live (threeRow A s a) (1+1) 0 0 0
  have y := g.atFirst w (three_read ..).1
  rw [append_size]
  have r := plain_three A k (nxt A s) a (tip A s) p.verified p.cap (g.more w) y
  rw [←p.rows,←p.endLine,←p.cold d.cold] at r
  exact r

theorem receive (g : Gate A k (tripled A s a)) (p : Receipt A s k t)
    (short : midLen A k s t (tip A s)=0) : Triple A t (φ A k a) := by
  have w := added d.live (threeRow A s a) (1+1) 0 0 0
  refine ⟨p.out,?_,mt p.tipHot.mp d.cold,?_,?_⟩
  · rw [p.cold d.cold];exact (p.icon d.live.1.stem.top).slot.trans d.slot
  · rw [p.cold d.cold];exact p.single d.edge short
  rw [←d.advance g p,append_size]
  exact p.verified.done p.cap (g.more w)

theorem step (g : Gate A k (tripled A s a)) (p : Receipt A s k t)
    (m : Supply A k (tripled A s a) u) (b : LowCopy A k s u t)
    (short : midLen A k s t (tip A s)=0) :
    Step A (tripled A s a) k u (tripled A t (φ A k a)) := by
  have q := d.receive g p short
  exact copied_silent d.silent q.silent (added d.live _ _ _ _ _) (added q.live _ _ _ _ _)
    p g m b (d.advance g p)

#print axioms step
end Triple

end
end GapStudy.ThreeSort.Local.Arith.Moves
