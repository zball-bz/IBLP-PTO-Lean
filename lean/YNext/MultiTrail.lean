import YNext.MultiOrder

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

theorem ray_owner (t : Ray B.A (sheet s) i i j) :
    (stamp m s i).owner<(stamp m s j).owner :=
  (Moment.owner_le (a.mono (t.info a.route).1 
    (a.route.link _ t.active.1 t.active.2.1).source.right (t.info a.route).2.2.2.1)).trans_lt
      (a.link _ t.active.1 t.active.2.1).early


theorem inside (t : Ray B.A (sheet s) i i j) : ¬start B.A (sheet s) i := by
  have v : Def B.H {Case.Val B} (fun j =>
      Ray B.A (sheet s) i i j → ¬start B.A (sheet s) i) := by
    have u := selfN B
    vector_form
  refine Case.strong _ v.forget ?_ _ t
  intro j ih h
  have e := a.route.link _ h.active.1 h.active.2.1
  rcases h.cases a.route with u|⟨_,u⟩
  · rw [←u]
    exact (a.link _ h.active.1 h.active.2.1).cont
  exact ih _ e.pLt u

theorem follows (t : Ray B.A (sheet s) i i j) :
    ¬start B.A (sheet s) i ∧ ∀ k, Arith.Moves.edge B.A (sheet s) j k →
      Bound (stamp m s j) (stamp m s i) (stamp m s k) := by
  let Q := fun j => Ray B.A (sheet s) i i j →
    ¬start B.A (sheet s) i ∧ ∀ k, Arith.Moves.edge B.A (sheet s) j k →
      Bound (stamp m s j) (stamp m s i) (stamp m s k)
  have b : Def B.H {Case.Val B} Q := by
    have a' := selfN B
    unfold Q
    vector_form
  refine Case.strong _ b.forget ?_ _ t
  intro j ih v
  obtain ⟨n,g,z⟩ := v.active
  have h := a.route.link _ n g
  have e' := a.link _ n g
  constructor
  · rcases v.cases a.route with f|⟨_,f⟩
    · rw [←f];exact e'.cont
    exact (ih _ h.pLt f).1
  intro k w
  have k' := e'.child k w
  rcases z.eq_or_lt with c|c
  · rwa [c]
  have l := v.split a.route h.stack c
  have y := Ray.incoming h.stack a.route
  have u := (ih _ (y.lt.trans (h.dest a.route).2.2.2.2) l).2 _ y
  have o := ((a.edge _ _ y).2 (a.inside h.stack)).1
  exact k'.descend (Moment.owner_le (a.mono (v.info a.route).1 y.right c.le)) (u.here o)

theorem lowerTo (x : Ray B.A (sheet s) i i j) (y : Ray B.A (sheet s) k k j)
    (l : i≤k) : Ahead (stamp m s i) (stamp m s k) := by
  rcases l.eq_or_lt with rfl|l
  · exact .refl _
  have e := y.incoming a.route
  exact ((a.follows (x.split a.route y l)).2 _ e).here ((a.edge _ _ e).2 (a.follows y).1).1

end Lawful

#print axioms Lawful.follows
#print axioms Lawful.lowerTo
end
end YNext.Inside.Language.Multi
