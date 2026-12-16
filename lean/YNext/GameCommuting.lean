import YNext.GameLinked

/-! A complete trial commutes with an endpoint exchange.
Inserted marks can introduce no new ordinals: their owner and
digit are taken from two strictly specified entries. -/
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


theorem Use.available (t : Use m s k g d) (p : Available E m s) (q : Available E m g) :
    Available E m d := by
  have f : Def B.H {Case.Val B} (fun i => listed d i → E.Ready (stamp m d i)) := by
    have u := selfN B
    inside_form
  apply Case.strong _ f.forget
  intro x ih v
  rcases lt_or_ge x (φ B.A k (P B.A k)) with h|h
  · rw [t.low _ h v]
    exact q _ ((t.step.low _ h).on.mpr v)
  obtain ⟨i,j,n,b,w,rfl⟩ := t.reply.locate h v
  rcases (zero_bound B.A j).eq_or_lt with z|z
  · rw [←z,add_zero,t.old _ n];exact p _ n
  have l : hot B.A (sheet s) i :=
    Classical.byContradiction fun l => z.not_ge (w.trans_eq (width_cold l))
  have u := t.put _ n b l _ z w
  have r := (t.reply.src.1.link _ n l).dest t.reply.src.1
  rw [width_hot l] at w
  have e := (t.reply.part_before r.1 r.2.1 w).trans (t.reply.gate.strict r.1 n r.2.2.2.2)
  have a := (t.reply.arc r.1 r.2.1).marked (j:=j) (w.trans (add_right_more _ _ _))
  have c := ih _ (e.trans_le (add_right_more _ _ _)) a
  rw [Exchange.Ready,u.1,u.2.2.1]
  exact ⟨(p _ n).1,c.2⟩

namespace Linked
variable (x : Linked E m s d)
include x

theorem offer (y : Linked E m g h) (a : Offer m s k g) : Offer m d k h := by
  rw [Offer,x.same,y.same]
  refine ⟨a.1,a.2.1,?_⟩
  intro i t l
  rw [x.domain] at t
  rw [y.tags _ (a.2.1.low.point _ t l).marked,x.tags _ t,a.2.2 i t l]

theorem active (a : Use m s k g f) (z : Linked E m f l) : Moved m d k l := by
  intro i p
  rw [x.domain] at p
  rw [z.tags _ (a.reply.track.icon p).marked,x.tags _ p,a.old _ p]

theorem filling (a : Use m s k g f) (z : Linked E m f l) : Fill m d k l := by
  intro i n b t j p w
  rw [x.domain] at n
  rw [x.same] at t
  rw [x.same,z.same] at w
  have y := (a.reply.src.1.link _ n t).dest a.reply.src.1
  have q₀ := w.trans_eq (width_hot t)
  have u : listed f (part B.A k (sheet s) (sheet f) (rho B.A (sheet s) i) j) :=
    (a.reply.arc y.1 y.2.1).marked (q₀.trans (add_right_more _ _ _))
  have r := a.reply.track.present n b w
  rw [x.same,z.same,x.tags _ n,z.tags _ u,z.tags _ r]
  exact (z.ready _ u).mirrors (z.ready _ r) (a.put i n b t j p w)

theorem use (y : Linked E m g h) (z : Linked E m f l) (a : Use m s k g f) :
    Use m d k h l := by
  refine ⟨by rw [x.same,y.same,z.same];exact a.step,z.lawful a.legal,?_,x.active a z,x.filling a z⟩
  intro i p b
  rw [z.domain] at b
  rw [z.tags _ b,y.tags _ ((a.step.low _ p).on.mpr b),a.low _ p b]

theorem transfer (y : Linked E m g h) (a : Use m s k g f) :
    ∃ l, Use m d k h l ∧ Linked E m f l := by
  obtain ⟨l,z⟩ := (a.available x.ready y.ready).present a.legal
  exact ⟨l,x.use y z a,z⟩

end Linked
#print axioms Use.available
#print axioms Linked.transfer
end
end YNext.Inside.Language
