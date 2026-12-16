import YNext.MultiGraphs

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


omit [Dimension B] in
theorem localize {P : Y→Prop} (p : BoundedDef.Def B.V Γ P) :
    Def B.H (params Γ) P := by
  obtain ⟨q,d,e,t,h⟩ := p
  exact ⟨q,d,e,fun i => available (t i),h⟩

omit [Dimension B] in
theorem promote_axis (p : BoundedDef.Point B.H Γ a) : Place B (params Γ) a := by
  apply (localize (B:=B) (Γ:=up Γ Canonical.Axis.val) p).comp id
  rintro _ ((rfl|⟨f,rfl⟩)|⟨v,rfl⟩)
  · exact Term.snd B.H _ _
  · exact (show Term B.H (params Γ) f.val from .inl (.inl f.property)).fst _
  exact (show Term B.H (params Γ) (fun _ => v) from .inl (.inr ⟨_,rfl⟩)).fst _

theorem promote (p : RowRec.Var B.H Γ r₀) : Local.Var B.H (params Γ) r₀ :=
  ⟨promote_axis p.target,fun i => localize (p.band i),fun i => promote_axis (p.digits i)⟩

theorem BoundRead (q : OpaqueRead R) : Knows B (params Γ) (fun _ => R) :=
  let ⟨v,h⟩ := q
  h (.inl (.inr ⟨v,rfl⟩))

def Supports (B : Case n) (Γ : Set (Y→B.U)) := ∀ v, Term B.H Γ (fun _ => v)

omit [Dimension B] in
theorem enough : Supports B (params Γ) := fun u => .inl (.inr ⟨u,rfl⟩)

omit [Dimension B] in
theorem Supports.comp (p : Supports B Γ) {π : Z→Y} (v : Map B.H Δ Γ π) :
    Supports B Δ := fun u => v.term (p u)

def InternalTest (P : Moment B m→Prop) :=
  ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄ (t : Y→Moment B m), Seen B Γ t → Supports B Γ →
    Def B.H Γ (fun y => P (t y))

theorem has_small (F : Script B m) (p : BoundedDef.Term Γ u₀)
    (h : RowRec.Var B.H Γ r₀) :
    BoundedDef.Def B.V Γ (fun y => F.Has (u₀ y) (r₀ y)) :=
  exposed (F.has_def (available p) (promote h))

#print axioms has_small
end
end YNext.Inside.Language.Multi
