import YNext.MultiCertify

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
variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {u₀ z₀ : Y→B.U} {r₀ t₀ : Y→Index B m}
variable {a₀ b₀ : Moment B m} {s t p : Index B m} {R S : Table B m}
variable {A C : Y→Table B m}

namespace Script
variable (F : Script B m) {g h l u v : B.U}

open RowRec.Stacked (Schedule)
open Bare.Reglue (Book)
variable {c : B.U} {G : Book B.H c} (D : Schedule G (Dimension.extra B) m)


include D in
theorem iterate : ∀ s, RowRec.Stacked.Live s → F.Has (G.L c) s := by
  have done : ∀ s, RowRec.Stacked.Live s → F.Done D s := by
    apply D.induction (F.done_small D)
    intro s v ih
    obtain ⟨i,j,q⟩ := D.roomAt s v
    have e := gate G.F B.H G.head (.inl q.2.2.1) q.2.1 q.2.2.2 (D.above s v) (D.lim s v)
    refine ⟨i,j,q,F.build e ?_⟩
    intro t w l
    obtain ⟨i,j,r,b⟩ := ih _ w l
    exact F.transfer b (G.F.nested B.H _ _ (D.earlierAt w v l r) (.inl (D.below s)))
  intro s v
  obtain ⟨i,j,r,b⟩ := done s v
  exact F.transfer b (G.F.nested B.H _ _ r.2.2.1 (.inr rfl))

theorem solve (s : GapStudy.Window.Supply B.H (dim B)) :
    ∃ R : Table B m, OpaqueRead R ∧ ∀ a x, R a x ↔ F.body a x (Until a R) := by
  obtain ⟨c,G,L,_⟩ := RowRec.Stacked.usable s ∅ m
  have h := F.iterate L
  refine ⟨F.step (F.pool (G.L c)),⟨G.L c,?_⟩,F.equation (fun t a => F.correct a (h _ a))⟩
  intro Y Γ e
  exact F.known_round (F.pool_def e) 3

end Script

theorem game_exists (T : Case.Table B) (m : ℕ) (s : GapStudy.Window.Supply B.H (dim B)) :
    ∃ R : Table B (m+1), Game T R := by
  obtain ⟨R,h,e⟩ := (game T m).solve s
  exact ⟨R,read_game h e⟩

#print axioms Script.solve
#print axioms game_exists
end
end YNext.Inside.Language.Multi
