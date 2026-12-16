import YNext.GameLongStep

/-! Closing a long row in the game. The new band is one higher,
and the tip returns to the top digit in slot zero. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

variable {E : Exchange B} {δ : Hull.Gate B}

open Hull (Low Rich Core)

variable {b : Fin (m+1)}

variable {c : Fin (m+1)}

theorem end_crown (a : Lawful m s) (v : Triple B.A (sheet s) i)
    (w : stamp m s i=crown B b 0) :
    stamp m s (tip B.A (sheet s))=crown B b 1 := by
  have e := (a.tone v.edge.right).one.mpr v.slot
  have y := (a.edge _ _ v.edge).2
    (fun h => v.slot.trans_ne (pos_one B.A).ne' (a.stem.begins _ v.edge.right h))
  obtain ⟨_,z,t⟩ := y.beforeOne e
  rw [w] at y z t
  exact Moment.equal y.1.symm z.symm t.symm e

theorem add_long (a : Lawful m s) (t : Triple B.A (sheet s) i)
    (w : stamp m s i=crown B b 0) (p : NextBand b c) :
    ∃ d, sheet d=longRow B.A (sheet s) i ∧ Added s d (crown B c 0) := by
  have h := added t.live (threeRow B.A (sheet s) i) 0 0 0 0
  refine a.silent (long_silent t) (.inl ⟨rfl,h.slot⟩) (fun e => h.start.mp e rfl)
    ?_ (fun e => (t.cold e).elim)
  rw [end_crown a t w]
  exact ⟨rfl,.inr ⟨rfl,p,rfl⟩⟩

theorem long_clear (z : Game T R) (a : Clear T R s) (t : Triple B.A (sheet s) i)
    (o : i=0 → start B.A (sheet s) i)
    (u : stamp m s i=crown B b 0) (p : NextBand b c)
    (w : Added s d (crown B c 0)) (r₀ : sheet d=longRow B.A (sheet s) i) :
    Clear T R d := by
  let X := fun d : B.O => ∃ s i, Clear T R s ∧ Triple B.A (sheet s) i ∧
    (i=0 → start B.A (sheet s) i) ∧ stamp m s i=crown B b 0 ∧
    sheet d=longRow B.A (sheet s) i ∧ Added s d (crown B c 0)
  have h : Internal X := by
    apply z.internal
    intro Y Γ u p q
    unfold X
    game_form
  refine clear_of h ⟨s,i,a,t,o,u,r₀,w⟩ w.legal ?_ ?_
  · rintro d ⟨s,i,a,t,o,u,e,_⟩
    rw [Good,e,longRow,(added t.live _ _ _ _ _).rows]
    exact a.three z t o u
  rintro d ⟨s,i,a,t,o,u,e,w⟩ k g v
  obtain ⟨f,r⟩ := w.receive a z v
  have m₀ := v.1.1
  have n := v.1.2.1
  rw [e] at m₀ n
  have j := r.blue a.1
  have l := long_receive t m₀ r.receipt j
  have edge₀ := t.edge.left
  have x := (r.moved _ edge₀).trans u
  obtain ⟨l₀,y,q⟩ := add_long r.result.1 l x p
  refine ⟨l₀,r.silent w q (by rw [e];exact (long_silent t).idle) ?_,f,_,r.result,l,?_,x,y,q⟩
  · rw [e,y];exact long_step t m₀ r.receipt j n r.low
  intro f
  apply (r.receipt.icon edge₀).start.mpr
  exact o (le_antisymm (le_of_not_gt fun h =>
    ((r.receipt.strict a.1.stem.root edge₀ h).trans_eq f).not_ge (zero_bound B.A _))
    (zero_bound B.A _))

theorem Clear.add_long (a : Clear T R s) (z : Game T R) (t : Triple B.A (sheet s) i)
    (o : i=0 → start B.A (sheet s) i)
    (u : stamp m s i=crown B b 0) (p : NextBand b c) :
    ∃ d, sheet d=longRow B.A (sheet s) i ∧ Added s d (crown B c 0) ∧ Clear T R d := by
  obtain ⟨d,e,w⟩ := Language.add_long a.1 t u p
  exact ⟨d,e,w,long_clear z a t o u p w e⟩

#print axioms Clear.add_long
end
end YNext.Inside.Language
