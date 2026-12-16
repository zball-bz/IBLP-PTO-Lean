import YNext.LimitedStair

/-! Sealing an A stair at an arbitrary permitted digit, leaving
the old digit in place until the next row has been chosen. -/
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


theorem fixed_stair (next : Adj U V) (blue : V.slot=1) (a : Lawful m s) (u : ASeat B.A (sheet s) i j k r)
    (x : stamp m s (tip B.A (sheet s))=U) :
    ∃ d, sheet d=sealedAt B.A (sheet s) r ∧ Added s d V := by
  have t := u.stair.written
  refine a.silent (u.stair.silent u.live u.cold) (.inr ⟨blue,?_⟩)
    (fun h => t.start.mp h rfl) (by rw [x];exact next) (fun h => (u.cold h).elim)
  rw [t.slot,u.last,zero_add]

theorem sealed_under (top : U.owner=brim B) (next : Adj U V)
    (blue : V.slot=1) (bound : V≤H) (z : CapGame T R H) (a : Clear T R s) (u : ASeat B.A (sheet s) i j k r)
    (x : stamp m s (tip B.A (sheet s))=U)
    (q : sheet d=sealedAt B.A (sheet s) r) (v : Added s d V) :
    Clear T R d := by
  let X := fun d => ∃ s i j k r, Clear T R s ∧ ASeat B.A (sheet s) i j k r ∧
    stamp m s (tip B.A (sheet s))=U ∧ sheet d=sealedAt B.A (sheet s) r ∧
    Added s d V
  have y : Internal X := by
    apply z.internal
    intro Y Γ u h p
    unfold X
    game_form
  refine clear_of y ⟨s,i,j,k,r,a,u,x,q,v⟩ v.legal ?_ ?_
  · rintro d ⟨s,i,j,k,r,a,u,x,q,_⟩
    rw [Good,q,u.stair.written.rows]
    exact a.stair_under z u (by rw [x];exact top) (Under.of_last a.1
      (by rw [x];exact next.incr.trans_le bound) (fun y => (u.cold y).elim))
  rintro d ⟨s,i,j,k,r,a,u,x,q,v⟩ h g c
  obtain ⟨f,e⟩ := v.limited_receive a z c
  have n := c.1.1
  have m₀ := c.1.2.1
  rw [q] at n m₀
  have t := u.stair.survey n e.receipt u.one u.cold (e.blue a.1)
  have p := u.receive t
  have w := (e.ends u.cold).trans x
  obtain ⟨l,r₀,o⟩ := fixed_stair next blue e.result.1 p w
  have d₀ : ¬hot B.A (sheet d) (nxt B.A (sheet s)) := by
    rw [q];exact (u.stair.silent u.live u.cold).idle
  refine ⟨l,e.silent v o d₀ ?_,f,_,_,_,_,e.result,p,w,r₀,o⟩
  rw [q,r₀];exact t.step n m₀ e.low

theorem Clear.seal_at (a : Clear T R s) (z : CapGame T R H)
    (top : U.owner=brim B) (next : Adj U V) (blue : V.slot=1) (bound : V≤H)
    (u : ASeat B.A (sheet s) i j k r)
    (x : stamp m s (tip B.A (sheet s))=U) :
    ∃ d, sheet d=sealedAt B.A (sheet s) r ∧ Added s d V ∧ Clear T R d := by
  obtain ⟨d,y,v⟩ := fixed_stair next blue a.1 u x
  exact ⟨d,y,v,sealed_under top next blue bound z a u x y v⟩



#print axioms Clear.seal_at
end
end YNext.Inside.Language
