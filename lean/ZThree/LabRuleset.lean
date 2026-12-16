import ZThree.TraceCalls

/-! The ordinary game read from the actual fixed query.
The upper bound is retained as a membership hypothesis. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    (t : History.TrueArithmetic M)
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable {v : Generic W K P} {θ ψ : Query} {c r L : Obj D} {k : (digits D t).N}

structure Plays (_H : Gauge W K P G) (v : Generic W K P) (θ : Query) : Prop where
  read : ∀ ⦃c r d⦄, W.has c → v.position c → Here r → before d c →
    (v.marking (G:=G) θ c r d ↔ Visible t v c r d ∧
      ¬∃ w, before w c ∧ Fault t v G θ c r d w ∧ Defends v G θ c r w)

structure Workspace (v : Generic W K P) (c : Obj D) : Prop where
  present : W.has c
  selected : v.position c

structure Win (v : Generic W K P) (G : Obj D) (θ : Query) (c r d : Obj D) : Prop where
  present : W.has c
  marking : v.marking (G:=G) θ c r d

theorem plays_of [_root_.Countable M.R] [_root_.Countable M.F]
    (h : Engine.Implements G θ (program t H).row) (v : Generic W K P) :
    Plays t H v θ :=
  ⟨fun _ _ _ m p i d => h v m p i d⟩

variable {t}

theorem Win.space (w : Win v G θ c r d) : Workspace v c :=
  ⟨w.present,w.marking.facts.2.2.2⟩

theorem Win.slot (w : Win v G θ c r d) : Here r := w.marking.facts.2.1
theorem Win.before (w : Win v G θ c r d) : Obj.before d c := w.marking.facts.2.2.1
theorem Win.owned (w : Win v G θ c r d) : W.has d := Scope.lower w.present w.before

theorem Win.visible (w : Win v G θ c r d) (a : Plays t H v θ) : Visible t v c r d :=
  ((a.read w.present w.space.selected w.slot w.before).mp w.marking).1

theorem Win.safe (w : Win v G θ c r d) (a : Plays t H v θ)
    (z : Obj.before s c) (k : Fault t v G θ c r d s) (f : Paid v G θ c r (calls s)) : False :=
  ((a.read w.present w.space.selected w.slot w.before).mp w.marking).2
    ⟨_,z,k,(Paid.trace k.1).mp f⟩

theorem Win.earlier (w : Win v G θ c r d) (a : Plays t H v θ)
    (m : Requested t v G θ c d k u) :
    Win v G θ (replaceAt (top D) c (cutAt t d k)) (cutSlot t d k) u := by
  refine ⟨?_,m.2⟩
  unfold replaceAt
  split
  · exact w.present
  exact Scope.lower w.owned ((w.visible a).board.pos_lt m.1.gate.cut)

theorem Win.supplier (w : Win v G θ c r d) (a : Plays t H v θ)
    (m : Requested t v G θ c d k u) : Obj.before u c := m.below (w.visible a) w.before

#print axioms plays_of
#print axioms Win.safe
end GapStudy.ThreeSort.Local.Obj.Lab
