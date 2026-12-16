import YNext.Variables

/-! Evaluate an arbitrary predicate of time on a four-coordinate label.
Each disjunct converts the non-top ordinals into explicit arguments,
so no top marker is accidentally used as an old set. -/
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


open Moment

def branches (a b : Ord B) (i : Fin m) (j : Fin 3) (P : Tick B (count m)→Prop) :=
  (∃ x y : Stage B, a=x.val ∧ b=y.val ∧ P (Moment.prior m,localTime B x i y j)) ∨
  (a=brim B ∧ ∃ y : Stage B, b=y.val ∧ P (moving i,pairTime B y j)) ∨
  (a=brim B ∧ b=brim B ∧ P (Moment.fixed i,small B j.val))

theorem branches_iff (a : Moment B m) (P : Tick B (count m)→Prop) :
    branches a.owner a.digit a.band a.slot P ↔ P a.time := by
  constructor
  · rintro (⟨x,y,p,q,h⟩|⟨p,y,q,h⟩|⟨p,q,h⟩)
    · have z := p.trans_lt x.property
      rw [a.early z]
      have t : (⟨a.owner,z⟩ : Stage B)=x := Subtype.ext p
      have v : (⟨a.digit,a.below.trans_lt z⟩ : Stage B)=y := Subtype.ext q
      rwa [t,v]
    · have z := q.trans_lt y.property
      rw [a.mobile p z,show (⟨a.digit,z⟩ : Stage B)=y from Subtype.ext q]
      exact h
    rw [terminal p q];exact h
  intro v
  rcases (Canonical.le_height B.H a.owner).lt_or_eq with t|t
  · rw [early t] at v
    exact .inl ⟨_,_,rfl,rfl,v⟩
  rcases (Canonical.le_height B.H a.digit).lt_or_eq with y|y
  · rw [mobile t y] at v
    exact .inr (.inl ⟨t,_,rfl,v⟩)
  rw [terminal t y] at v;exact .inr (.inr ⟨t,y,v⟩)

theorem Seen.at_time (h : Seen B Γ a) {P : Y→Tick B (count m)→Prop}
    (g : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
      ∀ (k : Fin (count m)) (x : Z→Stage B), Calc B Δ x →
      Def B.H Δ (fun z => P (π z) (k,x z))) :
    Def B.H Γ (fun y => P y (a y).time) := by
  have p : Def B.H Γ (fun y => branches (a y).owner (a y).digit (a y).band (a y).slot (P y)) := by
    refine h.cases (P:=fun y i j => branches (a y).owner (a y).digit i j (P y)) ?_
    intro i j
    have x := Eval.axis_eq h.owner (Eval.constAxis (brim B))
    have y := Eval.axis_eq h.digit (Eval.constAxis (brim B))
    refine Def.or ?_ (Def.or (x.and ?_) (x.and (y.and ?_)))
    · refine Local.Triangle.exOrd ?_
      intro Z Δ π u b l
      refine Local.Triangle.exOrd ?_
      intro J Θ ρ v c d
      let w := u.trans v
      have e := Calc.keep (B:=B) (x:=b ∘ ρ) (v.term l)
      have f := Calc.keep (B:=B) (x:=c) d
      exact (Eval.axis_eq (w.point h.owner) (Calc.on_axis e)).and
        ((Eval.axis_eq (w.point h.digit) (Calc.on_axis f)).and
          (g _ w _ _ (Calc.local_tick e f i j)))
    · refine Local.Triangle.exOrd ?_
      intro Z Δ π u b l
      have t := Calc.keep (B:=B) (x:=b) l
      exact (Eval.axis_eq (u.point h.digit) (Calc.on_axis t)).and (g _ u _ _ (Calc.pair t j))
    exact g _ (Map.refl _ _) (Moment.fixed i) _ (Calc.constant (small B j.val))
  exact p.congr (fun _ => branches_iff _ _)

theorem Seen.matches (h : Seen B Γ a) (i : Fin (count m))
    {o : Y→Stage B} (l : Term B.H Γ (mark B ∘ o)) :
    Def B.H Γ (fun y => (a y).time=(i,o y)) := by
  refine h.at_time (P:=fun y t => t=(i,o y)) ?_
  intro Z Δ π u k x v
  exact Calc.at_tick v (Calc.keep (x:=o ∘ π) (u.term l)) k i

#print axioms Seen.at_time
end
end YNext.Inside.Clock
