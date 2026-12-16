import YNext.MultiTwo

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
variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B}

variable {E : Exchange B} {δ : Hull.Gate B}
open Hull (Low Rich Core)
variable {A C : Key B} {b : Fin (m+1)} {d₀ : ℕ}

open Arith.Moves.Siblings


/-! A long row followed by a fixed number d of sibling leaves.
Reenter the invariant on the exact copied physical group, even
when the pivot is the long row rather than an earlier point. -/
theorem end_top (a : Lawful m s) (v : Triple B.A (sheet s) i)
    (w : stamp m s i=atTop b A 0) :
    stamp m s (tip B.A (sheet s))=atTop b A 1 := by
  have e := (a.tone v.edge.right).one.mpr v.slot
  have y := (a.edge _ _ v.edge).2
    (fun h => v.slot.trans_ne (pos_one B.A).ne' (a.stem.begins _ v.edge.right h))
  obtain ⟨_,z,t⟩ := y.beforeOne e
  rw [w] at y z t
  exact Moment.equal y.1.symm z.symm t.symm e


def ReadsTail (T : Case.Table B) (R : Table B (m+1)) (d₀ : ℕ)
    (b : Fin (m+1)) (A : Key B) :=
  ∀ s i, Clear T R s → Plant d₀ B.A (sheet s) i → (i=0 → start B.A (sheet s) i) →
    (0<d₀ → ¬start B.A (sheet s) i) → stamp m s i=atTop b A 0 →
      T.good (rows d₀ B.A (sheet s) i)

def Later (b : Fin (m+1)) (A : Key B) (U : Moment B (m+1)) :=
  U.owner=brim B ∧ U.slot=0 ∧ Allows U.owner U.digit ∧ (atTop b A 1).fee<U.fee

theorem Lowers.later (y : Lowers δ A C) (b : Fin (m+1)) : Later b C (atTop b A 0) :=
  ⟨rfl,rfl,y.before,Moment.fee_lt.mpr (.inr ⟨rfl,y.less⟩)⟩

theorem add_group (a : Lawful m s) (t : Plant d₀ B.A (sheet s) i)
    (w : stamp m s i=atTop b A 0) (p : Later b A U) :
    ∃ d, sheet d=cluster d₀ B.A (sheet s) i ∧ Added s d U := by
  have h := Siblings.written t.1.live i d₀
  refine a.silent (Siblings.silent t) (.inl ⟨p.2.1,h.slot⟩) (fun e => h.start.mp e rfl)
    ?_ p.2.2.1 (fun e => (t.1.cold e).elim)
  rw [end_top a t.1 w]
  exact ⟨p.1.symm,.inl ⟨p.2.1,p.2.2.2⟩⟩

theorem group_clear (z : Game T R) (a : Clear T R s) (t : Plant d₀ B.A (sheet s) i)
    (o : i=0 → start B.A (sheet s) i) (c : 0<d₀ → ¬start B.A (sheet s) i)
    (u : stamp m s i=atTop b A 0) (p : Later b A U)
    (w : Added s d U) (r₀ : sheet d=cluster d₀ B.A (sheet s) i)
    (h₀ : ReadsTail T R d₀ b A) : Clear T R d := by
  let X := fun d : B.O => ∃ s i, Clear T R s ∧ Plant d₀ B.A (sheet s) i ∧
    (i=0 → start B.A (sheet s) i) ∧ (0<d₀ → ¬start B.A (sheet s) i) ∧
    stamp m s i=atTop b A 0 ∧ sheet d=cluster d₀ B.A (sheet s) i ∧ Added s d U
  have h : Internal X := by
    apply z.internal
    intro Y Γ u p q
    unfold X
    vector_game
  refine clear_of h ⟨s,i,a,t,o,c,u,r₀,w⟩ w.legal ?_ ?_
  · rintro d ⟨s,i,a,t,o,c,u,e,_⟩
    rw [Good,e,(Siblings.written t.1.live _ _).rows]
    exact h₀ s i a t o c u
  rintro d ⟨s,i,a,t,o,c,u,e,w⟩ k g v
  obtain ⟨f,r⟩ := w.receive a z v
  have m₀ := v.1.1
  have n := v.1.2.1
  rw [e] at m₀ n
  have j := r.blue a.1
  have l := received t m₀ r.receipt j
  have edge₀ := t.1.edge.left
  have x := (r.moved _ edge₀).trans u
  obtain ⟨l₀,y,q⟩ := add_group r.result.1 l x p
  refine ⟨l₀,r.silent w q (by rw [e];exact (Siblings.silent t).idle) ?_,f,_,r.result,l,?_,?_,x,y,q⟩
  · rw [e,y];exact cluster_step t m₀ r.receipt j n r.low
  · intro f
    apply (r.receipt.icon edge₀).start.mpr
    exact o (le_antisymm (le_of_not_gt fun h =>
      ((r.receipt.strict a.1.stem.root edge₀ h).trans_eq f).not_ge (zero_bound B.A _))
      (zero_bound B.A _))
  exact fun p => mt (r.receipt.icon edge₀).start.mp (c p)

theorem ReadsTail.visit (h : ReadsTail T R d₀ b A) (z : Game T R) (a : Clear T R s)
    (t : Plant d₀ B.A (sheet s) i)
    (o : i=0 → start B.A (sheet s) i) (c : 0<d₀ → ¬start B.A (sheet s) i)
    (u : stamp m s i=atTop b A 0) (p : Later b A U) :
    ∃ d, sheet d=cluster d₀ B.A (sheet s) i ∧ Added s d U ∧ Clear T R d := by
  obtain ⟨d,e,w⟩ := add_group a.1 t u p
  exact ⟨d,e,w,group_clear z a t o c u p w e h⟩

#print axioms group_clear
#print axioms ReadsTail.visit
end
end YNext.Inside.Language.Multi
