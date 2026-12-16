import YNext.GameRequests

/-! Reflection of the game. A single low counterexample is enough:
all responses are unique for a fixed physical question and specified
supplier. No bound is assumed on arbitrary sequences of choices. -/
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

variable {E : Exchange B} {δ : Hull.Gate B} {a b c : Ord B}

open Hull (Low Rich Core)


namespace Locked
variable (x : Locked T R δ) (a₀ : Game T R)
  (earlier : ∀ V, V<U → Vertical R δ V) (bound : U.owner≤δ.val)

include x a₀ earlier bound

theorem falling_call (p : R U s) (q : Linked (rise δ) m s d) (c : Call R d k h)
    (l : Low δ h) : ∃ g, Linked (rise δ) m g h ∧ Call R s k g := by
  obtain ⟨g,w⟩ := low_present x.rich.toCore (a₀.fits c.2).1 l
  have b := q.rev.offer w.rev c.1
  have u := (a₀.fits p).2.1 _ b.1.cut
  have y := (Moment.owner_le u.le).trans bound
  refine ⟨g,w,b,(earlier _ u y _ _ w).mpr ?_⟩
  rw [←q.tags _ b.1.cut]
  exact c.2

theorem ascend (q : Linked (rise δ) m s d) (p : R U s) :
    R ((rise δ).shiftTime U) d := by
  have w := a₀.fits p
  refine (a₀.read _ _).mpr ⟨q.under w.1 (rise_ready.mpr bound) w.2,q.lawful w.1,?_⟩
  intro failed
  obtain ⟨h,l,u⟩ := x.fails d (q.low x.rich w.1) failed
  let X := fun d => ∃ s, Linked (rise δ) m s d ∧ Claim R U s
  have f : Internal X := by
    apply a₀.internal
    intro Y Γ u h e
    unfold X
    game_form
  refine u.impossible f ⟨_,q,p⟩ ?_ ?_
  · rintro ⟨s,t,r⟩
    rw [Good,t.same]
    exact ((a₀.read _ _).mp r).2.good
  rintro i _ ⟨s,t,r⟩ c
  obtain ⟨g,v,z⟩ := x.falling_call a₀ earlier bound r t c (ClosedRead.ask_low x.rich.toCore l i)
  obtain ⟨f,b,y⟩ := a₀.step r z
  obtain ⟨d,e,j⟩ := t.transfer v b
  exact ⟨d,e,f,j,y⟩

omit earlier bound in
theorem vertical (U : Moment B (m+1)) : Vertical R δ U := by
  refine a₀.earlier (P:=Vertical R δ) (fun _ h p => view_Vertical p _ h) ?_ U
  intro U ih bound s d h
  exact ⟨x.ascend a₀ ih bound h,descend a₀ ih bound h⟩

omit earlier bound in
theorem smaller (q : Linked (rise δ) m s d) (v : U.owner≤δ.val)
    (a : R ((rise δ).shiftTime U) d) : R U s :=
  (x.vertical a₀ _ v _ _ q).mpr a

omit earlier bound in
theorem bigger (q : Linked (rise δ) m s d) (v : U.owner≤δ.val)
    (a : R U s) : R ((rise δ).shiftTime U) d :=
  (x.vertical a₀ _ v _ _ q).mp a

end Locked

#print axioms Locked.vertical
#print axioms Locked.ascend
end
end YNext.Inside.Language
