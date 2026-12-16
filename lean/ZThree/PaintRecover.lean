import ZThree.PaintDecode

/-! A true cell is an actual well-formed board within its bound.
Completeness of the closed ray is carried over unchanged. -/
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
    {m n : (digits D t).N}

theorem Visible.real_room (e : Visible t v c r d) (p : v.position c) (h : before d c) :
    RoomFor t c r (actualCode c d) := by
  constructor
  · erw [rebase_sheet]
    exact fun _ m => e.decode_ranks h m
  erw [rebase_sheet]
  intro j a k
  erw [(e.relay_pos a k).2.1,rebase_J]
  exact e.decode_held p h a k

theorem Win.actual (q : Win v G θ c r d) : Cert v G θ c r (actualCode c d) :=
  ⟨d,q.before,q.marking,rfl⟩

theorem Cert.literal (w : Cert v G θ c r d) (p : Plays t H v θ) (u : W.has c) :
    Win v G θ c r (display c d) := by
  obtain ⟨s,m,q,rfl⟩ := w
  have e : Win v G θ c r s := ⟨u,q⟩
  rw [(e.visible p).board.encode m]
  exact e

theorem Cert.owned (w : Cert v G θ c r d) (H : Gauge W K P G) (u : W.has c) : W.has d := by
  obtain ⟨s,m,_,rfl⟩ := w
  exact rebase_owned H H.numbers.zero u (Scope.lower u m)

theorem Cert.basis (w : Cert v G θ c r d) (u : W.has c) : Workspace v c := by
  obtain ⟨_,_,q,_⟩ := w
  exact (Win.space ⟨u,q⟩)

theorem Cert.room (w : Cert v G θ c r d) (p : Plays t H v θ) (u : W.has c) :
    RoomFor t c r d := by
  obtain ⟨s,m,q,rfl⟩ := w
  have e : Win v G θ c r s := ⟨u,q⟩
  exact (e.visible p).real_room e.space.selected m

theorem Cert.good (w : Cert v G θ c r d) (p : Plays t H v θ) (u : W.has c) :
    Good t G d := by
  have z := (w.literal p u).good p
  unfold Good at z ⊢
  rwa [rebase_sheet] at z

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Visible.real_paint (e : Visible t v c r d) (H : Gauge W K P G)
    (p : Workspace v c) (h : Obj.before d c) : Paint t v (actualCode c d) := by
  refine ⟨e.board.changed _ _,?_,?_,?_,?_,?_⟩
  · erw [rebase_sheet]
    exact fun _ a => e.decode_selected p.selected a
  · intro x y w
    erw [rebase_sheet] at w
    exact e.decode_sorted h w
  · erw [rebase_sheet]
    intro i q k
    obtain ⟨r,s,l⟩ := e.relay_pos q k
    erw [r,s,l,rebase_J]
    exact e.hot_data q k
  · erw [rebase_sheet]
    intro i q k
    have z := (e.board.live.1.link _ q k).dest e.board.live.1
    have l := e.board.rank e.follows H (Scope.lower p.present h) z.1 q z.2.2.2.2
    have n : pos d (rho A (sheet d) i)≠top D :=
      l.elim (fun x => x.1) fun j b => (e.hot i q k).1 (j.1.symm.trans b)
    erw [e.decode_plain z.1 n,rebase_ray]
    exact (e.hot i q k).2.2.2.2.1
  erw [rebase_sheet]
  intro i j q k
  erw [(e.relay_pos q.left k).2.1,e.decoded_pos q.right,rebase_J]
  exact (e.held_next p.selected h k q).held

theorem Cert.paint (w : Cert v G θ c r d) (p : Plays t H v θ) (u : W.has c) :
    Paint t v d := by
  obtain ⟨s,m,q,rfl⟩ := w
  have e : Win v G θ c r s := ⟨u,q⟩
  exact (e.visible p).real_paint H e.space m

#print axioms Cert.paint
#print axioms Cert.room
#print axioms Cert.good
end GapStudy.ThreeSort.Local.Obj.Lab
