import ZThree.PaintChallenge

/-! Recovery of a real supplier from a displayed challenge. -/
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

variable {v : Generic W K P} {θ : Query} {c r f l : Obj D} {k : (digits D t).N}

noncomputable def localCut (t : History.TrueArithmetic M) (c d : Obj D) (k : M.N) :=
  replaceAt (top D) c (cutAt t d k)

theorem Requested.material (a : Requested t v G θ c d k u) (p : Plays t H v θ)
    (s : Visible t v c r d) (m : W.has c) (n : before d c) :
    Challenge t v G θ (actualCode c d) k (actualCode (localCut t c d k) u) := by
  have e := a.1
  have q : W.has (localCut t c d k) := by
    unfold localCut replaceAt
    split
    · exact m
    exact Scope.lower (Scope.lower m n) (s.board.pos_lt e.gate.cut)
  have l : Win v G θ (localCut t c d k) (cutSlot t d k) u := ⟨q,a.2⟩
  have g := (l.visible p).board
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [rebase_sheet];exact e.gate
  · rw [rebase_sheet,rebase_sheet];exact e.supply
  · erw [rebase_sheet]
    intro i h b
    have z := (e.supply.low.point i h b).marked
    erw [g.relabel (top D) (localCut t c d k) z,s.decoded_pos h]
    exact (expose_twice _ _ _).symm.trans (congrArg _ (e.points i h b))
  · erw [rebase_sheet]
    intro i h b j
    erw [rebase_ray,rebase_J]
    exact e.graphs _ h b j
  · erw [rebase_sheet,rebase_sheet,rebase_J,rebase_J]
    exact e.limited
  rw [cutSlot_same]
  unfold cutAt
  erw [s.decoded_pos e.gate.cut]
  exact l.actual

theorem Requested.cutBelow (a : Requested t v G θ c d k u)
    (s : Visible t v c r d) (n : before d c) :
    before (localCut t c d k) c ∨ localCut t c d k=c := by
  unfold localCut replaceAt
  split
  · exact .inr rfl
  exact .inl (trans (s.board.pos_lt a.1.gate.cut) n)

theorem Requested.same_cut (a : Requested t v G θ c d k u) (s : Visible t v c r d) :
    cutAt t (actualCode c d) k=localCut t c d k :=
  s.decoded_pos a.1.gate.cut

theorem Requested.restore (a : Requested t v G θ c d k u) (p : Plays t H v θ)
    (s : Visible t v c r d) (m : W.has c) (n : before d c) :
    display (localCut t c d k) (actualCode (localCut t c d k) u)=u := by
  have q : W.has (localCut t c d k) :=
    (a.cutBelow s n).elim (Scope.lower m) (fun e => e.symm ▸ m)
  have l : Win v G θ (localCut t c d k) (cutSlot t d k) u := ⟨q,a.2⟩
  exact (l.visible p).board.encode l.before

#print axioms Requested.material
end GapStudy.ThreeSort.Local.Obj.Lab
