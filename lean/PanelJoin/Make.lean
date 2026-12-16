import PanelJoin.Along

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


/-! Construction of actual positions and map arrays for an attachment.
Operations occur in the domain of the interpretation, including when
the array has nonstandard length. -/
open scoped Classical
structure Appended (t : History.TrueArithmetic M) (d : Obj D) (n : M.N)
    (u h s : Obj D) : Prop where
  base : Board t s
  code : sheet s=n
  old : Joined t d s
  label : pos s (nxt (digits D t) (sheet d))=u
  link : hot (digits D t) n (nxt (digits D t) (sheet d)) →
    J s (nxt (digits D t) (sheet d))=h

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem append_board (H : Gauge W K P G) (k0 : W.has d) (a0 : Board t d)
    (x : W.has u) (g : W.has h) (f : Tack A (sheet d) n)
    (v0 : Live A n) (z : Normalize A n) :
    ∃ s, W.has s ∧ Appended t d n u h s := by
  let α := (Obj D × Obj D) × Obj D
  let p := fun (y : α) (i : M.N) =>
    if i=nxt A (sheet y.1.1) then y.1.2 else pos y.1.1 i
  let q := fun (y : α) (i : M.N) =>
    if i=nxt A (sheet y.1.1) then y.2 else J y.1.1 i
  have b := ((Active.one k0).extra x).extra g
  obtain ⟨s,l,e⟩ := build t (H:=H) (p:=p) (q:=q) b v0 z
    (by unfold p;apply numeric_ite <;> lab_form) (by unfold q;apply numeric_ite <;> lab_form)
  have j := e.positions
  have r := e.links
  dsimp only [p,q] at j r
  have v := f.last.right
  have a : Joined t d s := by
    refine ⟨by erw [e.sheet];exact f,?_,?_⟩
    · intro i t0
      have k := a0.live.1.stem.below t0
      exact (j _ (f.inOld a0.live.1.stem t0)).trans (if_neg k.ne)
    intro i u z
    have k := a0.live.1.stem.below u
    have b := f.early.before i k
    exact (r i (b.on.mp u) ((b.hot u).mp z)).trans (if_neg k.ne)
  exact ⟨s,l,e.board,e.sheet,a,(j _ v).trans (if_pos rfl),fun h =>
    (r _ v h).trans (if_pos rfl)⟩

theorem cert_Appended (d : Datum H τ x) (n : Numeric H τ a)
    (u : Datum H τ y) (h : Datum H τ z) {s : X → Obj D} (b : Datum H τ s) :
    Ground H τ (fun i => Appended t (x i) (a i) (y i) (z i) (s i)) := by
  have f : Ground H τ (fun i => Board t (s i) ∧ sheet (s i)=a i ∧
      Joined t (x i) (s i) ∧ pos (s i) (nxt A (sheet (x i)))=y i ∧
        (hot A (a i) (nxt A (sheet (x i))) → J (s i) (nxt A (sheet (x i)))=z i)) :=
    by lab_form
  exact Ground.cast f fun _ _ =>
    ⟨fun q => ⟨q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2⟩,
      fun p => ⟨p.base,p.code,p.old,p.label,p.link⟩⟩

#print axioms append_board
#print axioms cert_Appended

end GapStudy.ThreeSort.Local.Obj.Lab
