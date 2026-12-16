import YNext.MultiRoutes

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O}
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {t₁ t₂ t₃ : Y→Moment B (m+1)}


namespace Lawful
variable (a : Lawful m s)
include a

theorem route : Route B.A (sheet s) := a.live.1
theorem stem : Stem B.A (sheet s) := a.live.1.stem
theorem tone (e : listed s i) : Tone (stamp m s i) (slot B.A (sheet s) i) :=
  (a.node i e).1


theorem valid (e : listed s i) : Allows (stamp m s i).owner (stamp m s i).digit :=
  (a.node i e).2.2

theorem begins (e : listed s i) (h : i=0 ∨ start B.A (sheet s) i) : Origin (stamp m s i) :=
  (a.node i e).2.1 h

theorem start_eq (e : Arith.Moves.edge B.A (sheet s) i j) :
    start B.A (sheet s) j ↔ (stamp m s i).owner<(stamp m s j).owner := by
  refine ⟨(a.edge i j e).1,fun p => Classical.byContradiction ?_⟩
  exact fun t => ((a.edge i j e).2 t).1.not_lt p

theorem advance (e : Arith.Moves.edge B.A (sheet s) i j) : stamp m s i<stamp m s j := by
  by_cases t : start B.A (sheet s) j
  · exact Moment.early_owner ((a.edge i j e).1 t)
  exact ((a.edge i j e).2 t).incr

theorem strict (l : listed s i) (r : listed s j) (p : i<j) : stamp m s i<stamp m s j := by
  suffices ∀ j, listed s j → i<j → stamp m s i<stamp m s j from this _ r p
  have f : Def B.H {Case.Val B} (fun j => listed s j → i<j → stamp m s i<stamp m s j) := by
    have t := selfN B
    vector_form
  apply Case.strong _ f.forget
  intro j ih g e
  have h := a.stem.parent j g ((zero_bound _ _).trans_lt e)
  rcases (a.stem.tight _ _ _ h l e).eq_or_lt with b|b
  · rw [b]
    exact a.advance h
  exact (ih _ h.lt h.left b).trans (a.advance h)

theorem mono (l : listed s i) (r : listed s j) (p : i≤j) : stamp m s i≤stamp m s j :=
  p.eq_or_lt.elim (fun z => (congrArg _ z).le) (fun z => (a.strict l r z).le)

theorem no_start (l : listed s i) (r : listed s j) (p : i<j)
    (t : (stamp m s i).owner=(stamp m s j).owner) : ¬ start B.A (sheet s) j := by
  have h := a.stem.parent j r ((zero_bound _ _).trans_lt p)
  have w := Moment.owner_le (a.mono l h.left (a.stem.tight _ _ _ h l p))
  exact fun e => t.not_lt (w.trans_lt ((a.start_eq h).mp e))

theorem blue_adjacent (l : listed s i) (r : listed s j) (p : i<j)
    (t : (stamp m s i).owner=(stamp m s j).owner)
    (v : (stamp m s i).band=(stamp m s j).band)
    (u : (stamp m s i).digit=(stamp m s j).digit)
    (w : (stamp m s j).slot=1) : Arith.Moves.edge B.A (sheet s) i j := by
  apply a.stem.immediate l r p
  intro k h b
  by_contra! c
  have x := a.strict l h c
  have y := a.strict h r b
  have o := le_antisymm (Moment.owner_le x.le) ((Moment.owner_le y.le).trans_eq t.symm)
  have e := o.symm.trans t
  have f := le_antisymm (Moment.band_le x.le o) ((Moment.band_le y.le e).trans_eq v.symm)
  have z := f.symm.trans v
  have d := le_antisymm (Moment.digit_le x.le o f)
    ((Moment.digit_le y.le e z).trans_eq u.symm)
  have b' := d.symm.trans u
  simp only [Moment.compare,o,f,d,e,z,b',lt_self_iff_false,true_and,
    false_or,w] at x y
  have x' := x.resolve_left (lt_irrefl _)
  have y' := y.resolve_left (lt_irrefl _)
  omega

end Lawful

theorem Under.limit (a : Under U s) (v : Lawful m s) : stamp m s (tip B.A (sheet s))<U :=
  a.1 _ v.stem.top

theorem Under.of_last (v : Lawful m s) (a : stamp m s (tip B.A (sheet s))<U)
    (p : hot B.A (sheet s) (tip B.A (sheet s)) →
      Bound (stamp m s (tip B.A (sheet s)))
        (stamp m s (rho B.A (sheet s) (tip B.A (sheet s)))) U) : Under U s :=
  ⟨fun i l => (v.mono l v.stem.top (v.stem.max i l)).trans_lt a,p⟩

#print axioms Lawful.strict
#print axioms Lawful.blue_adjacent
end
end YNext.Inside.Language.Multi
