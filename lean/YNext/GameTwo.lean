import YNext.GameResume

/-! Two-point rows may be added at any fixed admissible mark.
They remain two-point rows under every subsequent trial. -/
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


theorem add_two (a : Lawful m s) (t : PairRow B.A (sheet s))
    (u : Adj (stamp m s (tip B.A (sheet s))) U) (v : U.slot=1) :
    ∃ d, sheet d=paired B.A (sheet s) ∧ Added s d U := by
  have w := added t.live (twoRow B.A (sheet s)) 1 0 0 0
  exact a.silent t.silent (.inr ⟨v,w.slot⟩) (fun h => w.start.mp h rfl)
    u (fun h => (t.cold h).elim)

theorem two_clear (z : Game T R) (a : Clear T R s) (t : PairRow B.A (sheet s))
    (v : U.slot=1) (e : sheet d=paired B.A (sheet s)) (w : Added s d U) :
    Clear T R d := by
  let X := fun d : B.O => ∃ s, Clear T R s ∧ PairRow B.A (sheet s) ∧
    sheet d=paired B.A (sheet s) ∧ Added s d U
  have h : Internal X := by
    apply z.internal
    intro Y Γ u p q
    unfold X
    game_form
  refine clear_of h ⟨s,a,t,e,w⟩ w.legal ?_ ?_
  · rintro d ⟨s,a,t,e,w⟩
    rw [Good,e,(added t.live _ _ _ _ _).rows]
    exact a.two z t
  rintro d ⟨s,a,t,e,w⟩ k g c
  obtain ⟨f,r⟩ := w.receive a z c
  have m₀ := c.1.1
  have n := c.1.2.1
  rw [e] at m₀ n
  have l := t.receive m₀ r.receipt
  have b : Adj (stamp m f (tip B.A (sheet f))) U := by
    have y := (w.legal.edge _ _ w.step.last).2 (by
      rw [e];exact fun h => (added t.live _ _ _ _ _).start.mp h rfl)
    rw [w.keep _ a.1.stem.top,w.placed] at y
    rw [r.ends t.cold];exact y
  obtain ⟨l₀,u,v⟩ := add_two r.result.1 l b v
  refine ⟨l₀,r.silent w v (by rw [e];exact t.silent.idle) ?_,f,r.result,l,u,v⟩
  rw [e,u];exact t.step m₀ r.receipt n r.low

theorem Clear.add_two (a : Clear T R s) (z : Game T R) (t : PairRow B.A (sheet s))
    (u : Adj (stamp m s (tip B.A (sheet s))) U) (v : U.slot=1) :
    ∃ d, sheet d=paired B.A (sheet s) ∧ Added s d U ∧ Clear T R d := by
  obtain ⟨d,e,h⟩ := Language.add_two a.1 t u v
  exact ⟨d,e,h,two_clear z a t v e h⟩

#print axioms Clear.add_two
end
end YNext.Inside.Language
