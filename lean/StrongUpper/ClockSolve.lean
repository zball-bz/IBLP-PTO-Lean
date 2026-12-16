/- Adapted from the shared YNext/ClockSolve.lean. This version takes a
common bare head with all positive cuts, without arithmetic truth. -/
import StrongUpper.ClockHistory

/-! Complete all finite phases, each with an entire ordinal axis.
The local pieces of the original bare theory supply the levels.
Only a finite, externally fixed number of uniform body clauses is
needed. This does not use an enumeration of all reals. -/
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
variable (F : Program B m) {g h c z u i : B.U} {L : B.U→B.U}
variable {j k : Fin m} {q x y : Stage B}


theorem through (clock : Bare.Clock B.V B.H.height B.H.omega (j.val+1) (mark B q) c)
    (run : Levels.History.Runs B.V c g z)
    (anc : ∃ v t, Levels.Row B.V g B.H.height B.H.carrier v t)
    (prev : ∀ k < j, ∀ y, F.Witness k y) : F.Has z (j,q) := by
  obtain ⟨S⟩ := Bare.Endpoint.plan clock
  obtain ⟨L,H⟩ := PacketTower.family B.H run
  obtain ⟨_,_,rr⟩ := anc
  have head := (H.unique rr).symm
  have done : F.Done j q S L q := by
    by_contra no
    let fail := fun x : Stage B => x ≤ q ∧ ¬ F.Done j q S L x
    have defn : BoundedDef.Def B.V {mark B} fail :=
      (HullTriangle.le_mark (Γ:={mark B}) (x:=id) (y:=fun _ => q) (.inl rfl) (.const _)).and (F.done_def S H).neg
    obtain ⟨x,⟨l,d⟩,good⟩ := HullTriangle.least_ord defn ⟨q,le_rfl,no⟩
    obtain ⟨i,e⟩ := S.total (t:=mark B x) (l.lt_or_eq.imp (fun p => p) (congrArg (mark B)))
    obtain ⟨a,b,ma,h,mb,t⟩ := S.room e
    obtain ⟨lim,hi,mi⟩ := S.lim e
    have G := gate H B.H head (.inl mb) h t hi lim
    refine d ⟨i,mi,e,a,ma,h,b,mb,t,F.build G ?_⟩
    rintro ⟨k,y⟩ (v|⟨r,l₀⟩)
    · exact F.other (x:=x) S H e v (prev _ v _)
    change k=j at r
    change y<x at l₀
    subst k
    exact F.earlier (x:=x) S H e l₀
      (Classical.byContradiction fun z => good _ l₀ ⟨l₀.le.trans l,z⟩)
  obtain ⟨_,_,_,_,_,_,b,mb,_,w⟩ := done
  obtain ⟨_,_,r⟩ := run.2.2.2.2
  rw [H.unique r]
  exact F.transfer w (H.nested B.H _ _ mb (.inr rfl))

theorem fill (c : ∀ j<m, Piece B.V B.H.height B.H.carrier B.H.omega u (j+1)) :
    ∀ j q, F.Witness j q ∧ F.Has u (j,q) := by
  intro j
  induction j using (wellFounded_lt (α:=Fin m)).induction with
  | h j ih =>
    intro q
    obtain ⟨t,g,z,clock,run,anc,sub⟩ := c j.val j.isLt (mark B q) q.property
    have b := F.through (j:=j) (q:=q) clock run anc (fun k l y => (ih k l y).1)
    exact ⟨⟨_,_,_,clock,run,b⟩,F.transfer b sub⟩

theorem obtain_pool : ∃ u, ∀ t, F.Has u t := by
  obtain ⟨u,h⟩ := (B.global m).localSupply
  have t := F.fill (u:=u) (fun i l => h i (by omega))
  exact ⟨u,fun w => (t _ _).2⟩

def Reads (R : Oracle B m) :=
  ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄ (i : Fin m) (o : Y→Stage B) (x : Y→B.O),
    BoundedDef.Term Γ (mark B ∘ o) → BoundedDef.Term Γ (slot B ∘ x) →
      BoundedDef.Def B.V Γ (fun w => R (i,o w) (x w))

theorem readable (u : B.U) : Reads (F.pool u) := by
  intro Y Γ j o x a b
  let Δ := {x : Y→B.U | BoundedDef.Term Γ x}
  have h : Term B.H Δ (fun _ => u) := .inl (BoundedDef.Term.const _)
  have w := F.pool_def h _ (Map.refl _ _) j o x (.inl a) (.inl b)
  exact w.forget.comp id (fun _ t => t)

/-- Uniform recursion through m copies of the whole old height,
for any bounded body with arbitrary payloads in the old universe. -/
theorem solve :
    ∃ R : Oracle B m, Reads R ∧ ∀ t x, R t x ↔ F.body t x (Guard R t) := by
  obtain ⟨u,h⟩ := F.obtain_pool
  exact ⟨_,F.readable u,fun t => F.correct (h t)⟩

end Program
#print axioms Program.solve
end
end GapStudy.GapNext.StrongUpper.Clock
