import ZThree.BoardExt

/-! Numerical Step determines the new skeleton. Once this is
known the actual positions are forced by the earlier source
columns. The outgoing maps, then the ray table, are determined
in turn. -/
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

variable {v : Generic W K P} {r c : Obj D}
    {k m : (digits D t).N}

theorem Board.off (p : Board t s) (l : ¬Arith.Moves.on A (sheet s) m) :
    pos s m=top D := by
  refine val_default ?_
  rintro ⟨_,_,h⟩
  exact l ((Writes.read p.labels (nat_inj D)).mp h).1

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Update.positions (a : Update t v c r d k u s) (b : Update t v c r d k u w)
    (p : Visible t v c r d) (H : Gauge W K P G) (y : W.has s) (z : W.has w) :
    ∀ m, pos s m=pos w m := by
  have e := a.step.unique b.step
  refine numeric2 t H (Q:=fun s w i => pos s i=pos w i) y z ?_ ?_
  · lab_form
  intro i ih
  by_cases h : Arith.Moves.on A (sheet s) i
  · rcases lt_or_ge i (Arith.Moves.φ A k (Arith.Moves.P A k)) with l|l
    · exact (a.copy i l h).1.trans (b.copy i l (e ▸ h)).1.symm
    obtain ⟨j,m,g,d',q,rfl⟩ := a.step.reply.locate l h
    rcases (zero_bound A m).eq_or_lt with f|f
    · erw [←f,add_zero]
      exact (a.bases j g d').trans (b.bases j g d').symm
    have hot' : hot A (sheet d) j := by
      apply Classical.byContradiction;intro n
      exact f.not_ge (q.trans_eq (width_cold n))
    have v := ((a.new _ g d' hot' m q).1 f).2.2
    have w' := ((b.new _ g d' hot' m (e ▸ q)).1 f).2.2
    have o := (physical_sides A _ _ _ _ a.step.reply.gate d'
      (a.step.reply.src.1.stem.bounded _ g) (q.trans (a.step.reply.track.distance g d'))).1
    rw [ih _ o] at v
    exact (p.hot_data g hot').unique v w'
  have m : ¬Arith.Moves.on A (sheet w) i := e ▸ h
  exact (a.result.board.off h).trans (b.result.board.off m).symm

theorem Update.unique (a : Update t v c r d k u s) (b : Update t v c r d k u w)
    (p : Visible t v c r d) (H : Gauge W K P G) (y : W.has s) (z : W.has w) : s=w := by
  have e := a.step.unique b.step
  have g := a.positions b p H y z
  refine a.result.board.det b.result.board H y z e (fun _ _ => g _) ?_
  intro i h q
  rcases lt_or_ge i (Arith.Moves.φ A k (Arith.Moves.P A k)) with l|l
  · exact ((a.copy i l h).2 q).trans ((b.copy i l (e ▸ h)).2 (e ▸ q)).symm
  obtain ⟨j,m,u,l0,d',rfl⟩ := a.step.reply.locate l h
  have hot' : hot A (sheet d) j := by
    apply Classical.byContradiction;intro n
    have r := le_antisymm (d'.trans_eq (width_cold n)) (zero_bound _ _)
    rw [r,add_zero] at q
    exact a.step.reply.track.idle _ u l0 n q
  have h1 := ((a.new _ u l0 hot' m d').2 q).2
  have h2 := ((b.new _ u l0 hot' m (e ▸ d')).2 (e ▸ q)).2
  exact h1.trans ((congrArg (fun x => trim x (J d j)) (g _)).trans h2.symm)

#print axioms Update.unique
end GapStudy.ThreeSort.Local.Obj.Lab
