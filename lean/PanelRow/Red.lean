import PanelRow.Advance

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
    {i₀ j₀ k m n l b₀ y₀ x₀ R S V : (digits D t).N}

variable {ψ : Query} {δ β γ : Obj D}


/-! A red central edge only needs the map up to that edge's
right endpoint. The restriction to the pivot is the current row's
guide and the full map is the outgoing label. -/
structure RedLift (t : History.TrueArithmetic M) (v : Generic W K P)
    (G : Obj D) (θ ψ : Query) (d : Obj D) (R : M.N) (c β h : Obj D) : Prop where
  lift : Liftable (digits D t) (sheet d) R
  red : Arith.Moves.slot (digits D t) (sheet d) (center (digits D t) R)=0
  color : RowLabel t d R c (Branch.trim (pos d (pivot (digits D t) R)) h)
  map : At h (pos d (pivot (digits D t) R)) c
  route : Branch.Reach v G θ ψ (pos d (minPt (digits D t) R)) (pos d (pivot (digits D t) R))
    (pos d (center (digits D t) R)) β h

namespace RedLift
variable (a0 : RedLift t v G θ ψ d R c β h)
local notation "Y" => center A R
local notation "I" => pivot A R
local notation "N" => nxt A (sheet d)
include a0

theorem bound : before c β := a0.route.root.retained.bound a0.map
theorem usable (p : Paint t v d) : Usable t v G θ ψ d R c (Branch.trim (pos d I) h) :=
  ⟨a0.color,(a0.route.steps a0.map (.inl rfl) (p.selected _ a0.lift.work.cut)).2 _ (nat_mem _ _)⟩
theorem active (b : Insert t d R c h s) : hot A (sheet s) N := by
  erw [b.code]
  exact a0.lift.writes.burns.mpr a0.red

theorem endGraph (b : Insert t d R c h s) : J s N=h := b.link (a0.active b)

theorem parents (b : Joined t d s) (q : sheet s=shortStep A (sheet d) R) :
    pos s (Arith.Moves.e A (sheet s) N)=pos d Y ∧
    pos s (Arith.Moves.p A (sheet s) N)=pos d I := by
  erw [Arith.Moves.e,Arith.Moves.p,q,a0.lift.writes.content a0.lift.work.form.1]
  exact ⟨b.positions _ a0.lift.work.central.right,b.positions _ a0.lift.work.cut⟩

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem attach (p : Plays t H v θ) (wb : W.has β)
    (q : Cert v G θ c (exitSlot t d R) d) :
    ∃ s, W.has s ∧ Paint t v s ∧ Insert t d R c h s := by
  have wc := Scope.lower wb a0.bound
  have x := q.paint p wc
  have w := a0.lift.writes
  have b := a0.usable x
  obtain ⟨s,ws,f⟩ := append_board H (q.owned H wc) x.base wc
    (Scope.lower wb a0.route.root.base.graph) w.tack a0.lift.attached w.stamp.norm
  refine ⟨s,ws,f.paint p wc q ws (b.1.follows x H (q.owned H wc) b.2) ?_,
    f.old,f.code,f.label,by erw [f.code];exact f.link⟩
  have u := a0.route.arrow a0.map
  intro m
  have g := f.base.sole f.old.numeric.last.right (by erw [f.code];exact m)
  erw [f.code,Arith.Moves.e,w.content a0.lift.work.form.1,f.link m] at g
  erw [Arith.Moves.e,Arith.Moves.p,w.content a0.lift.work.form.1,w.fires m,
    f.old.positions _ a0.lift.work.central.right,f.old.positions _ a0.lift.work.cut,g]
  exact ⟨u.toPass,a0.route.root.base.all⟩

theorem room (H : Gauge W K P G) (b : Insert t d R c h s)
    (ws : W.has s) (x : Paint t v s) : RoomFor t β (Terms.tag D 0) s := by
  apply x.room_last H ws (Terms.tag_mem _ _)
  · erw [b.joined.numeric.endAt,b.place]
    exact .inl a0.bound
  erw [b.joined.numeric.endAt,(a0.parents b.joined b.code).1,a0.endGraph b]
  exact fun _ => a0.route.root.retained

#print axioms attach
#print axioms room
end RedLift

end GapStudy.ThreeSort.Local.Obj.Lab
