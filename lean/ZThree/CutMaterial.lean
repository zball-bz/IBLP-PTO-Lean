import ZThree.ReCutPaint

/-! Canonical creation of a shortened board with a chosen
terminal position and a chosen terminal map. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}

variable [_root_.Countable M.R] [_root_.Countable M.F]
open scoped Classical

structure Spelled (t : History.TrueArithmetic M) (d : Obj D) (n : M.N)
    (x h s : Obj D) : Prop where
  base : Board t s
  code : sheet s=n
  label : pos s (tip (digits D t) n)=x
  link : hot (digits D t) n (tip (digits D t) n) → J s (tip (digits D t) n)=h
  recut : ReCut t d s

theorem spell (H : Gauge W K P G) (k : W.has d) (a : Board t d)
    (x : W.has u) (g : W.has h) (f : Prune A (sheet d) n) (z : Normalize A n)
    (c : CanChange t d n u) :
    ∃ s, W.has s ∧ Spelled t d n u h s := by
  let α := ((Obj D × Obj D) × Obj D) × Obj D
  let p := fun (y : α) (i : M.N) =>
    if i=tip A (digit y.1.1.2) then y.1.2 else pos y.1.1.1 i
  let q := fun (y : α) (i : M.N) =>
    if i=tip A (digit y.1.1.2) then y.2 else J y.1.1.1 i
  have b := (((Active.one k).extra (Scope.down H.numbers.omega (nat_mem D n))).extra x).extra g
  have d' := build t (H:=H) (p:=p) (q:=q) b (f.live a.live) z
    (by unfold p;apply numeric_ite <;> lab_form) (by unfold q;apply numeric_ite <;> lab_form)
  obtain ⟨s,l,m⟩ := d'
  have j := m.positions
  have r := m.links
  dsimp only [p,q] at j r
  erw [digit_num D n] at j r
  have cp := m.sheet
  have y := j _ f.last
  erw [if_pos rfl] at y
  have w (e : hot A n (tip A n)) : J s (tip A n)=h := by
    have k := r _ f.last e
    erw [if_pos rfl] at k
    exact k
  refine ⟨s,l,m.board,cp,y,w,⟨?_,?_,?_,?_⟩⟩
  · rwa [cp]
  · erw [cp];intro i e l
    exact (j _ e).trans (if_neg l.ne)
  · erw [cp];intro i e l x
    exact (r _ e x).trans (if_neg l.ne)
  erw [cp,y];exact c

theorem material (H : Gauge W K P G) (k : W.has d) (a : Paint t v d)
    (x : W.has u) (g : W.has h) (f : Prune A (sheet d) n) (z : Normalize A n)
    (c : CanChange t d n u) (m : v.position u) (e : SafeTail t d n h) :
    ∃ s, W.has s ∧ Spelled t d n u h s ∧ Paint t v s ∧ Fold t d s := by
  obtain ⟨s,l,q⟩ := spell H k a.base x g f z c
  have j : SafeTail t d (sheet s) (J s (tip A (sheet s))) := by
    erw [q.code]
    intro b
    erw [q.link b];exact e b
  have b : v.position (pos s (tip A (sheet s))) := by erw [q.code,q.label];exact m
  exact ⟨s,l,q,q.recut.complete H a q.base k l j b⟩

#print axioms material
end GapStudy.ThreeSort.Local.Obj.Lab
