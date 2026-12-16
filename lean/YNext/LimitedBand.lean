import YNext.LimitedLong

/-! A long row starts the next band at an arbitrary permitted
digit. In the last band it will start at zero. -/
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

variable {H : Moment B (m+1)}


theorem enter_band (a : Lawful m s) (t : Triple B.A (sheet s) i)
    (w : stamp m s i=crown B b 0) (p : Adj (crown B b 1) U) :
    ∃ d, sheet d=longRow B.A (sheet s) i ∧ Added s d U := by
  have h := added t.live (threeRow B.A (sheet s) i) 0 0 0 0
  refine a.silent (long_silent t) (.inl ⟨(p.one rfl).2.2,h.slot⟩) (fun e => h.start.mp e rfl)
    ?_ (fun e => (t.cold e).elim)
  rw [end_crown a t w]
  exact p

theorem entered_clear (z : CapGame T R H) (bound : U≤H) (a : Clear T R s) (t : Triple B.A (sheet s) i)
    (o : i=0 → start B.A (sheet s) i)
    (u : stamp m s i=crown B b 0) (p : Adj (crown B b 1) U)
    (w : Added s d U) (r₀ : sheet d=longRow B.A (sheet s) i) :
    Clear T R d := by
  let X := fun d : B.O => ∃ s i, Clear T R s ∧ Triple B.A (sheet s) i ∧
    (i=0 → start B.A (sheet s) i) ∧ stamp m s i=crown B b 0 ∧
    sheet d=longRow B.A (sheet s) i ∧ Added s d U
  have h : Internal X := by
    apply z.internal
    intro Y Γ u p q
    unfold X
    game_form
  refine clear_of h ⟨s,i,a,t,o,u,r₀,w⟩ w.legal ?_ ?_
  · rintro d ⟨s,i,a,t,o,u,e,_⟩
    rw [Good,e,longRow,(added t.live _ _ _ _ _).rows]
    exact a.bounded_three z t o u (by rw [end_crown a.1 t u];exact p.incr.trans_le bound)
  rintro d ⟨s,i,a,t,o,u,e,w⟩ k g v
  obtain ⟨f,r⟩ := w.limited_receive a z v
  have m₀ := v.1.1
  have n := v.1.2.1
  rw [e] at m₀ n
  have j := r.blue a.1
  have l := long_receive t m₀ r.receipt j
  have edge₀ := t.edge.left
  have x := (r.moved _ edge₀).trans u
  obtain ⟨l₀,y,q⟩ := enter_band r.result.1 l x p
  refine ⟨l₀,r.silent w q (by rw [e];exact (long_silent t).idle) ?_,f,_,r.result,l,?_,x,y,q⟩
  · rw [e,y];exact long_step t m₀ r.receipt j n r.low
  intro f
  apply (r.receipt.icon edge₀).start.mpr
  exact o (le_antisymm (le_of_not_gt fun h =>
    ((r.receipt.strict a.1.stem.root edge₀ h).trans_eq f).not_ge (zero_bound B.A _))
    (zero_bound B.A _))

theorem Clear.enter_band (a : Clear T R s) (z : CapGame T R H) (bound : U≤H) (t : Triple B.A (sheet s) i)
    (o : i=0 → start B.A (sheet s) i)
    (u : stamp m s i=crown B b 0) (p : Adj (crown B b 1) U) :
    ∃ d, sheet d=longRow B.A (sheet s) i ∧ Added s d U ∧ Clear T R d := by
  obtain ⟨d,e,w⟩ := Language.enter_band a.1 t u p
  exact ⟨d,e,w,entered_clear z bound a t o u p w e⟩



theorem crown_jump {c : Fin (m+1)} (p : NextBand b c) :
    Adj (crown B b 1) (crown B c 0) := ⟨rfl,.inr ⟨rfl,p,rfl⟩⟩

theorem last_jump (p : NextBand b (Fin.last m)) :
    Adj (crown B b 1) (lastPlace B m 0 0) := ⟨rfl,.inr ⟨rfl,p,rfl⟩⟩

#print axioms Clear.enter_band
end
end YNext.Inside.Language
