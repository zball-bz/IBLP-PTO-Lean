import YNext.MultiMinimum
import YNext.MultiInvariant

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


variable {P : Moment B m→Prop}

theorem minimum (p : InternalTest P) (t : ∃ z, P z) :
    ∃ z, P z ∧ ∀ w, w<z → ¬P w := by
  obtain ⟨z,h,a⟩ := least_value p t Moment.owner (fun _ _ _ q => q.owner)
  let Q := fun x => P x ∧ x.owner=z.owner
  obtain ⟨y,e,b⟩ := least_finite (P:=Q) ⟨z,h,rfl⟩ Moment.band
  let C := fun x => Q x ∧ x.band=y.band
  have j : InternalTest C := fun _ _ _ s q =>
    ((p _ s q).and (Eval.axis_eq s.owner (Eval.constAxis _))).and (s.band _)
  obtain ⟨u,r,d⟩ := least_digit j ⟨y,e,rfl⟩
  let D := fun x => C x ∧ x.digit=u.digit
  obtain ⟨v,g,l⟩ := least_finite (P:=D) ⟨u,r,rfl⟩ Moment.slot
  refine ⟨v,g.1.1.1,?_⟩
  intro w m n
  rcases (Moment.compare _ _).mp m with x|⟨x,t⟩
  · exact (x.trans_eq g.1.1.2).not_ge (a w n)
  have f : Q w := ⟨n,x.trans g.1.1.2⟩
  rcases t with y|⟨y,t⟩
  · exact (y.trans_eq g.1.2).not_ge (b w f)
  have k : C w := ⟨f,y.trans g.1.2⟩
  rcases t with z|⟨z,t⟩
  · exact (z.trans_eq g.2).not_ge (d w k)
  exact t.not_ge (l w ⟨k,z.trans g.2⟩)

theorem induction (p : InternalTest P)
    (step : ∀ U, (∀ V, V<U → P V) → P U) : ∀ U, P U := by
  intro U
  by_contra e
  obtain ⟨t,a,b⟩ := minimum (P:=fun t => ¬P t) (fun _ _ _ v h => (p _ v h).neg) ⟨U,e⟩
  exact a (step _ fun w q => of_not_not (b w q))

theorem Game.earlier {T : Case.Table B} {R : Table B (m+1)} (z : Game T R)
    {P : Moment B (m+1)→Prop}
    (d : ∀ {Y : Type} {Γ : Set (Y→B.U)} (t : Y→Moment B (m+1)), Seen B Γ t →
      Knows B Γ (fun _ => R) → Def B.H Γ (fun y => P (t y)))
    (step : ∀ U, (∀ V, V<U → P V) → P U) : ∀ U, P U := by
  obtain ⟨v,h⟩ := z.known
  exact induction (fun _ _ t l b => d t l (h (b v))) step

#print axioms Game.earlier
end
end YNext.Inside.Language.Multi
