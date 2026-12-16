import PanelStair.Blue

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! A finite derivation of each required child of op 030 (r+1).
The grade r is a positive external natural number. The index h is
the number of times since the first high position that a new high
position has become current. The address a records the start of its
blue segment, retained under all later extensions at that position. -/
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
variable {a : A.N}

structure Anchor (A : World) (s a : A.N) : Prop where
  live : Live A s
  marked : on A s a
  zero : slot A s a=0
  closed : ¬start A s a
  blue : AllBlue A s a
  cold : ¬hot A s (tip A s)

theorem Anchor_iff {A : World} {s a : A.N} : Anchor A s a ↔
    (Live A s) ∧
    (on A s a) ∧
    (slot A s a=0) ∧
    (¬start A s a) ∧
    (AllBlue A s a) ∧
    (¬hot A s (tip A s)) := by
  constructor
  · intro t;exact ⟨t.live,t.marked,t.zero,t.closed,t.blue,t.cold⟩
  rintro ⟨v0,v1,v2,v3,v4,v5⟩
  exact ⟨v0,v1,v2,v3,v4,v5⟩

theorem Anchor_def {Γ : Context} {s a : Value Γ} (h0 : Term Γ s) (h1 : Term Γ a) :
    Def Γ (fun A ctx => Anchor A (s A ctx) (a A ctx)) := by
  simp only [Anchor_iff]
  route_form


abbrev initialOne (A : World) := paired A (blank A 1)
abbrev initialTwo (A : World) := tripled A (initialOne A) 0
abbrev platform (A : World) := promoted A (initialTwo A) 0
abbrev firstThree (A : World) := Arith.diagram A IBLP.base
abbrev highStart (A : World) := sealedAt A (platform A) (firstThree A)
abbrev preRow (A : World) (s x i : A.N) := laterRow A (promoted A s 0) x i
theorem preRow_def {Γ : Context} {s x i : Value Γ} (h0 : Term Γ s) (h1 : Term Γ x) (h2 : Term Γ i) :
    Term Γ (fun A ctx => preRow A (s A ctx) (x A ctx) (i A ctx)) := by
  unfold preRow
  route_form


/-- A proper prefix of a B staircase. The last row also has
a blue centre, so it advances, not just eliminates. -/
structure OpenRows (A : World) (s a m x : A.N) : Prop where
  anchor : Anchor A s a
  movable : slot A s (tip A s)≠0
  flight : BlueFlight A (promoted A s 0) x m
  length : size A x=size A (raw A s)+(m+1)
  first : ∀ i, i≤m → minPt A (preRow A s x i)=a
  piv : ∀ i, i≤m → a<pivot A (preRow A s x i)
  old : ∀ i, i≤m → center A (preRow A s x i)<tip A s
  cost : ∀ i, i≤m → slot A s (pivot A (preRow A s x i))=i+1

theorem OpenRows_iff {A : World} {s a m x : A.N} : OpenRows A s a m x ↔
    (Anchor A s a) ∧
    (slot A s (tip A s)≠0) ∧
    (BlueFlight A (promoted A s 0) x m) ∧
    (size A x=size A (raw A s)+(m+1)) ∧
    (∀ i, i≤m → minPt A (preRow A s x i)=a) ∧
    (∀ i, i≤m → a<pivot A (preRow A s x i)) ∧
    (∀ i, i≤m → center A (preRow A s x i)<tip A s) ∧
    (∀ i, i≤m → slot A s (pivot A (preRow A s x i))=i+1) := by
  constructor
  · intro t;exact ⟨t.anchor,t.movable,t.flight,t.length,t.first,t.piv,t.old,t.cost⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩

theorem OpenRows_def {Γ : Context} {s a m x : Value Γ} (h0 : Term Γ s) (h1 : Term Γ a) (h2 : Term Γ m) (h3 : Term Γ x) :
    Def Γ (fun A ctx => OpenRows A (s A ctx) (a A ctx) (m A ctx) (x A ctx)) := by
  simp only [OpenRows_iff]
  route_form


inductive Build (A : World) (r : ℕ) : ℕ → A.N → A.N → Prop where
  | first : Build A r 0 (tip A (platform A)) (highStart A)
  | long {h a s b} (prev : Build A r h a s) (cost : 0<r)
      (p : Triple A s b) (l : a≤b) : Build A r h a (tripled A s b)
  | seal {h a s u x} (prev : Build A r h a s) (j : ℕ) (cost : j+1≤r)
      (p : BSeat A s a u (number A j) x) : Build A r h a (sealedAt A s x)
  | openRows {h a s x} (prev : Build A r h a s) (j : ℕ) (cost : j+1≤r)
      (p : OpenRows A s a (number A j) x) :
      Build A r (h+1) (tip A s) (opening A s x (number A j+1))

namespace OpenRows
variable (d : OpenRows A s a m x)
local notation "S" => promoted A s 0
local notation "C" => opening A s x
include d

theorem promoted_ok : Prune A s S := promoted_prune d.anchor.live.1.stem (.inl d.movable)

theorem center_old (l : i≤m) : on A s (center A (preRow A s x i)) :=
  d.promoted_ok.sub (d.flight.edges _ l).right

theorem cool (l : i≤m) : slot A S (center A (preRow A s x i))≠0 := by
  have v := d.center_old l
  rw [←((promoted_data d.anchor.live.1.stem 0).early _ (d.old _ l)).slot v]
  exact d.anchor.blue _ v ((d.piv _ l).trans (d.flight.edges _ l).lt)

theorem cold_center (l : i≤m) : slot A ((C) i) (center A (preRow A s x i))≠0 :=
  let h := (d.flight.edges _ l).right
  mt (fun a => ((chain_existing d.flight.live h x i).slot h).trans a) (d.cool l)

theorem pivot_cost (l : i≤m) :
    slot A ((C) i) (pivot A (preRow A s x i))=i+1 := by
  have q := d.flight.edges i l
  rw [opening,←(chain_existing d.flight.live q.left x i).slot q.left]
  exact ((promoted_data d.anchor.live.1.stem 0).early _ (q.lt.trans (d.old _ l))).symm.slot
    q.left |>.trans (d.cost _ l)

theorem index (l : i≤m) :
    Live A ((C) i) ∧ Work A ((C) i) (preRow A s x i) ∧
      Silent A ((C) i) ((C) (i+1)) := by
  obtain ⟨p,v⟩ := d.flight.stage l
  refine ⟨p,v,?_⟩
  rw [opening,opening,chain_step d.flight.live.2.2.canonical]
  exact v.silent p (d.cold_center l)

theorem final_table : raw A ((C) (m+1))=x := by
  apply scene_closed d.flight.scene
  rw [(promoted_data d.anchor.live.1.stem 0).rows,d.length]

#print axioms index
#print axioms final_table
end OpenRows

end
end GapStudy.ThreeSort.Local.Arith.Moves
