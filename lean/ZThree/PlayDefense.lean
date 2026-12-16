import ZThree.UpdateUnique

/-! The invariant rule with one explicit answer per challenge.
This form follows *after* proving uniqueness for the entire
set-valued reply, not just for its numerical fields. -/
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

variable [_root_.Countable M.R] [_root_.Countable M.F]
    {v : Generic W K P} {θ : Query} {c r : Obj D} {Q : Obj D → Prop}

theorem establish (e : Plays t H v θ) (b : Workspace v c) (j : Here r)
    (w : before d c) (h : Q d) (a : v.Supported (OneArg D) Q)
    (s : ∀ x, before x c → Q x → Visible t v c r x)
    (g : ∀ x, before x c → Q x → Good t G x)
    (p : ∀ x, before x c → Q x → ∀ k u, Requested t v G θ c x k u →
      ∃ y, before y c ∧ Update t v c r x k u y ∧ (Q y ∨ Win v G θ c r y)) :
    Win v G θ c r d := by
  refine Defense.establish ⟨a,s,g,?_,?_⟩ e b j w h
  · intro x m q k u f
    obtain ⟨y,l,t,_⟩ := p _ m q _ _ f
    exact ⟨y,(actual_part b.present b.selected.allowed).mpr l,t⟩
  intro x m q k u y f l j
  obtain ⟨z,b',t,v⟩ := p _ m q _ _ f
  have r := t.unique j (s _ m q) H (Scope.lower b.present b') (Scope.lower b.present l)
  exact r ▸ v

theorem begin_game (e : Plays t H v θ) (b : Workspace v c) (j : Here r)
    (w : before d c) (a : Visible t v c r d) (g : Good t G d)
    (k : ∀ x, ¬Gate A x (sheet d)) : Win v G θ c r d := by
  refine establish (Q:=fun y => d=y) e b j w rfl
    (v.plain (Plain.eq (Mark.const (Scope.lower b.present w)) (Mark.id W)))
    (fun _ _ r => r ▸ a) (fun _ _ r => r ▸ g) ?_
  rintro _ _ rfl x _ h
  exact (k _ h.1.gate).elim

#print axioms establish
#print axioms begin_game
end GapStudy.ThreeSort.Local.Obj.Lab
