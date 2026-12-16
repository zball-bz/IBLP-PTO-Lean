import ZThree.PaintOrder

/-! Displaying an actual marked board at any legal rank uses
only the endpoint symbol and objects of the endpoint stage. -/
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

theorem Paint.display_old (p : Paint t v d) (a : Arith.Moves.on A (sheet d) m)
    (h : before (pos d m) c) : pos (display c d) m=pos d m :=
  (p.base.relabel c (top D) a).trans (retained fun e => irrefl _ (e ▸ h))

theorem Paint.display_top (p : Paint t v d) (a : Arith.Moves.on A (sheet d) m)
    (h : pos d m=c) : pos (display c d) m=top D := by
  erw [p.base.relabel c (top D) a,h,replaced]

theorem Paint.display_pos (p : Paint t v d) (a : Arith.Moves.on A (sheet d) m) :
    pos (display c d) m=top D ↔ pos d m=c := by
  refine ⟨?_,p.display_top a⟩
  intro h
  by_contra k
  exact p.actual a (((p.base.relabel c _ a).trans (retained k)).symm.trans h)

theorem Paint.display_room (p : Paint t v d) (k : RoomFor t c r d) :
    Permitted t v r (display c d) := by
  unfold Permitted
  erw [rebase_sheet]
  intro i h
  refine ⟨?_,fun q => k.bound h ((p.display_pos h).mp q)⟩
  rcases k.upper h with a|a
  · right
    erw [p.display_old h a]
    exact p.selected _ h
  exact .inl (p.display_top h a)

theorem Paint.display_sorted (p : Paint t v d) (k : RoomFor t c r d) :
    Ordered t (display c d) := by
  unfold Ordered
  erw [rebase_sheet]
  intro i j q
  have s := p.sorted _ _ q
  constructor
  · intro v
    have w := s.1 v
    have l : before (pos d i) c := (k.upper q.right).elim
      (trans w) (fun e => e ▸ w)
    erw [p.display_old q.left l]
    refine ⟨p.actual q.left,?_⟩
    rcases k.upper q.right with a|a
    · exact .inr (by erw [p.display_old q.right a];exact w)
    exact .inl (p.display_top q.right a)
  intro h
  erw [p.base.relabel c (top D) q.left,p.base.relabel c (top D) q.right,s.2 h]

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Paint.display_in (p : Paint t v d) (H : Gauge W K P G) (u : W.has d)
    (a : Workspace v c) (k : RoomFor t c r d) : before (display c d) c := by
  obtain ⟨S,rfl,l,o⟩ := a.selected.stage
  refine (before_ordinal _ _).mpr ((p.base.changed _ _).inside H a.present l o
    (rebase_owned H a.present H.numbers.zero u) ?_ ?_)
  · intro i h
    erw [rebase_sheet] at h
    rcases k.upper h with t|t
    · erw [p.display_old h t];exact (before_ordinal _ _).mp t
    erw [p.display_top h t];exact (nat_inside D _).up o.1
  intro i h j
  erw [rebase_sheet] at h j
  erw [rebase_J]
  exact (before_ordinal _ _).mp (k.arrows i h j).1

#print axioms Paint.display_in

theorem Paint.display_stacked (p : Paint t v d) (H : Gauge W K P G) (u : W.has d)
    (a : Workspace v c) (k : RoomFor t c r d) : Stacked t v c (display c d) := by
  unfold Stacked
  erw [rebase_sheet]
  intro i h m
  have z := p.base.live.1.link _ h m
  have l := z.dest p.base.live.1
  have e := p.before_hot H u k z.source.right h m z.eLt.le
  have b := p.before_hot H u k z.source.left h m z.pLt.le
  have f := p.before_hot H u k l.1 h m l.2.2.2.2.le
  have j := p.hot_earlier k h m
  erw [p.display_old h j,p.display_old z.source.right e,p.display_old z.source.left b,
    p.display_old l.1 f,rebase_J,rebase_ray]
  have t' := (p.selected _ z.source.right).allowed
  refine ⟨p.actual h,p.actual z.source.right,p.actual z.source.left,p.relay _ h m,
    p.full _ h m,fun _ => (room_actual a.selected.allowed).mpr ⟨t',(k.arrows _ h m).2⟩,?_⟩
  intro y q
  rcases k.upper q.right with d'|d'
  · exact .inr ⟨(p.display_pos q.right).not.mpr (fun e => irrefl _ (e ▸ d')),
      by erw [p.display_old q.right d'];exact p.given _ _ q m⟩
  exact .inl ⟨p.display_top q.right d',
    (room_actual a.selected.allowed).mpr ⟨t',(k.arrows _ h m).2⟩⟩

theorem Paint.visible (p : Paint t v d) (H : Gauge W K P G) (u : W.has d)
    (a : Workspace v c) (k : RoomFor t c r d) : Visible t v c r (display c d) :=
  ⟨p.base.changed _ _,p.display_room k,p.display_sorted k,p.display_stacked H u a k⟩

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem Paint.win (p : Paint t v d) (h : Win v G θ c r (display c d)) :
    Cert v G θ c r d :=
  ⟨_,h.before,h.marking,(p.roundtrip _).symm⟩

#print axioms Paint.visible
end GapStudy.ThreeSort.Local.Obj.Lab
