import YNext.Calculate

/-! Uniform bounded tests for arbitrary moment variables. The
ambient order need not be well founded externally, so the finite
coordinates in these lemmas are genuinely external finite sets. -/
namespace YNext.Inside.Clock
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open _root_.OmegaY.PTO.Gap.Thin.Canonical (Axis)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}

open Bare.Endpoint.Local (Point Eval)
variable {a b : Y→Moment B m}


structure Seen (B : Case n) (Γ : Set (Y→B.U)) (a : Y→Moment B m) : Prop where
  owner : Point B.H Γ (fun y => (a y).owner)
  digit : Point B.H Γ (fun y => (a y).digit)
  band : ∀ i, Def B.H Γ (fun y => (a y).band=i)
  phase : ∀ i, Def B.H Γ (fun y => (a y).slot=i)

namespace Seen

theorem comp (h : Seen B Γ a) {π : Z→Y} (u : Map B.H Δ Γ π) : Seen B Δ (a ∘ π) :=
  ⟨u.point h.owner,u.point h.digit,fun i => (h.band i).comp π u,fun i => (h.phase i).comp π u⟩

theorem fixed (u : Moment B m) : Seen B Γ (fun _ => u) :=
  ⟨Eval.constAxis _,Eval.constAxis _,fun _ => Def.constProp _ _,fun _ => Def.constProp _ _⟩

theorem cases (h : Seen B Γ a) {P : Y→Fin m→Fin 3→Prop}
    (p : ∀ i j, Def B.H Γ (fun y => P y i j)) :
    Def B.H Γ (fun y => P y (a y).band (a y).slot) := by
  have d := Def.any B.H (p:=fun i y => (a y).band=i ∧ ∃ j, (a y).slot=j ∧ P y i j)
    (fun i => (h.band i).and (Def.any B.H (fun j => (h.phase j).and (p i j))))
  exact d.congr (fun _ => by simp)

theorem before (h : Seen B Γ a) (u : Seen B Γ b) :
    Def B.H Γ (fun y => (a y).Lt (b y)) := by
  refine (Eval.axis_lt h.owner u.owner).or ((Eval.axis_eq h.owner u.owner).and ?_)
  let P := fun y (i : Fin m) (j : Fin 3) (k : Fin m) (l : Fin 3) => i<k ∨ i=k ∧
    ((a y).digit<(b y).digit ∨ (a y).digit=(b y).digit ∧ j<l)
  refine h.cases (P:=fun y i j => P y i j (b y).band (b y).slot) (fun i j =>
    u.cases (P:=fun y k l => P y i j k l) (fun k l => ?_))
  exact (Def.constProp B.H (i<k)).or ((Def.constProp B.H (i=k)).and
    ((Eval.axis_lt h.digit u.digit).or
      ((Eval.axis_eq h.digit u.digit).and (Def.constProp B.H (j<l)))))
end Seen

theorem exMoment {P : Y→Moment B m→Prop}
    (p : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
      ∀ a : Z→Moment B m, Seen B Δ a → Def B.H Δ (fun z => P (π z) (a z))) :
    Def B.H Γ (fun y => ∃ a, P y a) := by
  have z : Def B.H Γ (fun y => ∃ b : Ord B, ∃ i : Fin m, ∃ j : Fin 3,
      ∃ x : Set.Iic b, P y ⟨b,i,x.val,j,x.property⟩) := by
    refine Local.exAxis ?_
    intro Z Δ π h b u
    refine Def.any _ (fun i => Def.any _ (fun j => ?_))
    obtain ⟨v,w⟩ := RowMatrix.digit_bound B.H
    refine Def.exFiber (Local.axes B.H w) (fun _ x => x.val) ?_ ?_
    · have l := Eval.axis_lt (u.fst Axis.val)
        (Eval.axis (Term.snd B.H Δ (Axis.val (M:=B.H))))
      exact l.neg.congr fun _ => not_lt.trans ⟨fun e => ⟨⟨_,e⟩,rfl⟩,fun ⟨x,e⟩ => e ▸ x.property⟩
    intro J Θ ρ g v e
    exact p _ (h.trans g) _ ⟨g.point u,Eval.axis e,
      fun y => Def.constProp B.H (i=y),fun y => Def.constProp B.H (j=y)⟩
  exact z.congr fun _ => ⟨fun ⟨b,i,j,x,h⟩ => ⟨_,h⟩,
    fun ⟨a,h⟩ => ⟨a.owner,a.band,a.slot,⟨a.digit,a.below⟩,h⟩⟩

theorem allMoment {P : Y→Moment B m→Prop}
    (p : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
      ∀ a : Z→Moment B m, Seen B Δ a → Def B.H Δ (fun z => P (π z) (a z))) :
    Def B.H Γ (fun y => ∀ a, P y a) :=
  (exMoment (P:=fun y a => ¬P y a) (fun π m a v => (p π m a v).neg)).neg.congr
    (fun _ => by simp)

#print axioms exMoment
end
end YNext.Inside.Clock
