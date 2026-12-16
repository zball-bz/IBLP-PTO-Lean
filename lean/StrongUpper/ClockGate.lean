/- Adapted from the shared YNext/ClockGate.lean. This version takes a
common bare head with all positive cuts, without arithmetic truth. -/
import StrongUpper.ClockPass

/-! At an actual limit tick beyond the old height, the next two
levels place a certified answer graph containing all earlier cells.
This works for any bounded body with arbitrary old payloads. -/
namespace GapStudy.GapNext.StrongUpper.Clock
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open _root_.OmegaY.PTO.Gap.Thin.Canonical (Axis)
open scoped Classical
noncomputable section
variable {m : ℕ} {B : Scene}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}

namespace Program
variable (F : Program B m) {g h u v b : B.U} {s t q : Tick B m}


theorem space (a : Gate B.H u b) (t : Tick B m) (x : B.O) :
    ∃ z, Mem B.V z u ∧ record t x z := by
  obtain ⟨y,p,q⟩ := a.closed.pair _ _
    (a.safe _ (.old (B.H.num_old (B.tag t.1.val))))
    (a.safe _ (.old (HeadClock.obj B.H t.2).property))
  obtain ⟨v,l,h⟩ := a.closed.pair _ _ (a.safe _ (.old B.H.shared)) (a.safe _ (.old x.property))
  obtain ⟨z,e,r⟩ := a.closed.pair _ _ p l
  exact ⟨z,e,Quad.make r q h⟩

theorem build (a : Gate B.H u b) (past : ∀ v, Before v t → F.Has u v) : F.Has b t := by
  obtain ⟨A,D,P,tr,m,row,step⟩ := a.next
  let Γ : Set (B.U × B.U → B.U) := {Prod.fst, Prod.snd}
  have w : Def B.H Γ (fun x => F.write t x.1 x.2) :=
    F.write_def _ (.inl (by simp [Γ])) (.inl (by simp [Γ]))
  have j : BoundedDef.Available B.V Γ u A := by
    rintro _ (rfl|h)
    · exact .inr ⟨u,m,fun _ => rfl⟩
    change _=_ at h
    rw [h];exact .inl fun _ => rfl
  obtain ⟨g,e,f⟩ := Local.placement w u A b D P tr
    (fun _ h => tr _ m _ (a.safe _ h)) j row step
  refine ⟨g,e,F.certify (Y:=A) past ?_ f⟩
  intro z t
  obtain ⟨p,l,h⟩ := space a z t
  exact ⟨_,tr _ m _ l,h⟩

end Program
#print axioms Program.build
end
end GapStudy.GapNext.StrongUpper.Clock
