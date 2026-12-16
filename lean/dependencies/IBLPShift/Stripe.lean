import IBLPShift.Back

/-! A single q-path carrying independently variable finite segments.
The separator must actually read the final edge of the preceding
segment. A mere long chain in the diagram would not suffice. -/
namespace IBLP.Shift
open WF030
variable {X Y : Diagram} {C : Line} {i j k m n a b c x y z p v : Nat} {L : List Nat}

structure InkBase (X : Diagram) : Prop where
  one : Header X 0 1
  two : Qedge X 1 2

structure Tick (X : Diagram) (a b : Nat) : Prop extends Qedge X a b where
  high : 2<a
  row : line X b=short2 0 1 2 a b

inductive Stroke (X : Diagram) : Nat → Nat → Nat → Prop where
  | nil (x : Nat) : Stroke X x 0 x
  | cons {x y z n : Nat} : Tick X x y → Stroke X y n z → Stroke X x (n+1) z

structure Divider (X : Diagram) (p v : Nat) : Prop extends Qedge X p v where
  row : line X v=three (line X p).father p v

inductive Stripes (X : Diagram) : Nat → List Nat → Nat → Prop where
  | nil (x : Nat) : Stripes X x [] x
  | cons {n x y z t : Nat} {L : List Nat} :
      Stroke X x (n+1) y → Divider X y z → Stripes X z L t → Stripes X x (n::L) t

theorem InkBase.lift (d : InkBase X) (l : X <+: Y) : InkBase Y :=
  ⟨d.one.lift l,d.two.lift l⟩

theorem InkBase.initial (d : InkBase X) (l : Y <+: X) (e : 2≤Y.length) : InkBase Y := by
  have h : line X 1=WF030.two 0 1 := by
    cases d.one with
    | first _ f => exact f
    | next b f => have := b.lt;omega
  exact ⟨.first (d.one.edge.initial l (by omega)) ((lineInitial l (by omega) (by decide)).symm.trans h),
    d.two.initial l e⟩

theorem Tick.lift (d : Tick X x y) (l : X <+: Y) : Tick Y x y :=
  ⟨d.toQedge.lift l,d.high,(lineInitial l d.bound (by have:=d.lt;omega)).trans d.row⟩

theorem Tick.initial (d : Tick X x y) (l : Y <+: X) (e : y≤Y.length) : Tick Y x y :=
  ⟨d.toQedge.initial l e,d.high,(lineInitial l e (by have:=d.lt;omega)).symm.trans d.row⟩

theorem Tick.route (d : Tick X x y) : Routed X 0 1 y :=
  .short (by have:=d.lt;have:=d.high;omega) d.row

theorem Tick.back (d : Tick X x y) (h : InkBase X) : Back X x y := d.route.back_at h.one d.toQedge

theorem Divider.jump (d : Divider X y z) (h : InkBase X) (g : Tick X x y) :
    Back X y z := by
  have q := d.row
  rw [g.father] at q
  exact g.route.three_back h.one (by have:=g.high;omega) g.toQedge d.lt q

theorem Divider.lift (d : Divider X y z) (q : 0<y) (l : X <+: Y) : Divider Y y z := by
  refine ⟨d.toQedge.lift l,?_⟩
  rw [lineInitial l d.bound (Nat.lt_trans q d.lt),lineInitial l
      (Nat.le_trans (Nat.le_of_lt d.lt) d.bound) q,d.row]

theorem Divider.initial (d : Divider X y z) (q : 0<y) (l : Y <+: X) (e : z≤Y.length) :
    Divider Y y z := by
  refine ⟨d.toQedge.initial l e,?_⟩
  rw [←lineInitial l e (Nat.lt_trans q d.lt),←lineInitial l
      (Nat.le_trans (Nat.le_of_lt d.lt) e) q,d.row]

namespace Stroke

theorem le (w : Stroke X x n y) : x≤y := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons d _ ih => exact Nat.le_trans (Nat.le_of_lt d.lt) ih

theorem lt (w : Stroke X x (n+1) y) : x<y := by
  cases w with | cons d f => exact Nat.lt_of_lt_of_le d.lt f.le

theorem high (w : Stroke X x (n+1) y) : 2<x := by
  cases w with | cons d _ => exact d.high

theorem bound (w : Stroke X x (n+1) y) : y≤X.length := by
  induction n generalizing x with
  | zero => cases w with | cons d f => cases f;exact d.bound
  | succ n ih => cases w with | cons _ f => exact ih f

theorem back (w : Stroke X x n y) (h : InkBase X) : Back X x y := by
  induction w with
  | nil => exact .same _ _
  | cons d _ ih => exact (d.back h).trans ih

theorem lift (w : Stroke X x n y) (l : X <+: Y) : Stroke Y x n y := by
  induction w with
  | nil => exact .nil _
  | cons d _ ih => exact .cons (d.lift l) ih

theorem initial (w : Stroke X x n y) (l : Y <+: X) (e : y≤Y.length) : Stroke Y x n y := by
  induction w with
  | nil => exact .nil _
  | cons d w ih => exact .cons (d.initial l (Nat.le_trans w.le e)) (ih e)

theorem last (w : Stroke X x (n+1) y) : ∃ t, Stroke X x n t ∧ Tick X t y := by
  induction n generalizing x with
  | zero =>
    cases w with
    | cons d f => cases f; exact ⟨_,.nil _,d⟩
  | succ n ih =>
    cases w with
    | cons d r =>
      obtain ⟨u,e,t⟩ := ih r
      exact ⟨_,.cons d e,t⟩

theorem snoc (w : Stroke X x n y) (d : Tick X y z) : Stroke X x (n+1) z := by
  induction w with
  | nil => exact .cons d (.nil _)
  | cons t _ ih => exact .cons t (ih d)

theorem road (w : Stroke X x (n+1) y) : ∃ L, Road X x L y ∧ L.length=n := by
  induction n generalizing y with
  | zero =>
    cases w with
    | cons d f => cases f;exact ⟨[],.last d.toQedge,rfl⟩
  | succ n ih =>
    obtain ⟨u,v,t⟩ := w.last
    obtain ⟨L,a,b⟩ := ih v
    exact ⟨_,a.more t.toQedge,by rw [List.length_append,b,List.length_singleton]⟩

theorem size (w : Stroke X x (n+1) y) : (inner X x y).length=n := by
  obtain ⟨L,a,b⟩ := w.road
  rw [inner,a.inside_eq (Nat.le_refl _),b]
end Stroke

namespace Stripes

theorem le (w : Stripes X x L y) : x≤y := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons d f _ ih => exact Nat.le_trans (Nat.le_of_lt (Nat.lt_trans d.lt f.lt)) ih

theorem back (w : Stripes X x L y) (h : InkBase X) : Back X x y := by
  induction w with
  | nil => exact .same _ _
  | cons d f _ ih =>
    obtain ⟨_,_,g⟩ := d.last
    exact ((d.back h).trans (f.jump h g)).trans ih

theorem initial (w : Stripes X x L y) (l : Y <+: X) (e : y≤Y.length) : Stripes Y x L y := by
  induction w with
  | nil => exact .nil _
  | cons d f t ih =>
    have q := t.le
    have s := d.lt
    have z := f.lt
    exact .cons (d.initial l (by omega)) (f.initial (by omega) l (by omega)) (ih e)

theorem lift (w : Stripes X x L y) (l : X <+: Y) : Stripes Y x L y := by
  induction w with
  | nil => exact .nil _
  | cons d f _ ih =>
    exact .cons (d.lift l) (f.lift (by have:=d.lt;omega) l) ih

theorem snoc (w : Stripes X x L y) (d : Stroke X y (n+1) b) (q : Divider X b z) :
    Stripes X x (L++[n]) z := by
  induction w with
  | nil => exact .cons d q (.nil _)
  | cons v f _ ih => exact .cons v f (ih d)
end Stripes
end IBLP.Shift
