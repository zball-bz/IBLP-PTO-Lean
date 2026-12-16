import KPLevels.ClassCollect

/-! Relative interpretation of an ordinary first-order formula in
the definable class L. The extra guard is positively existential,
and induction in the surrounding KP allows arbitrary formulas. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Formula EdgeCode

def evaluateL (V : Relation U) (σ : ℕ → U) : Formula → Prop
  | .eq i j => σ i=σ j
  | .rel _ i j => Mem V (σ i) (σ j)
  | .neg p => ¬ evaluateL V σ p
  | .and p q => evaluateL V σ p ∧ evaluateL V σ q
  | .ex i p => ∃y, InL V y ∧ evaluateL V (update σ i y) p
  | _ => False

theorem class_eval {p : Formula} (m : Matrix false p) (σ : ℕ → Obj V) :
    evaluateL V (fun i => (σ i).val) p ↔ Sat (inL V) p σ := by
  have ext (σ : ℕ → Obj V) (i) (x : Obj V) :
      (fun j => (update σ i x j).val)=update (fun j => (σ j).val) i x.val := by
    funext j
    by_cases e : j=i <;> simp [e]
  have go {q : Formula} (i) (σ : ℕ → Obj V)
      (h : ∀τ : ℕ → Obj V, evaluateL V (fun i => (τ i).val) q ↔ Sat (inL V) q τ) :
      evaluateL V (fun i => (σ i).val) (.ex i q) ↔ Sat (inL V) (.ex i q) σ := by
    constructor
    · rintro ⟨x,u,m⟩
      exact ⟨⟨x,u⟩,(h _).mp (by rw [ext];exact m)⟩
    rintro ⟨x,m⟩
    exact ⟨x.val,x.property,by rw [←ext];exact (h _).mpr m⟩
  induction m generalizing σ with
  | eq => exact Subtype.val_inj
  | mem => rfl
  | neg _ ih => exact not_congr (ih σ)
  | both _ _ ih jh => exact and_congr (ih _) (jh _)
  | exists' i _ _ ih => exact go i σ ih
  | @bd p i j _ _ ih =>
    exact go (q:=(bel i j).and p) i σ (fun τ => and_congr Iff.rfl (ih τ))

namespace Core
variable (H : Core V) [Nonempty U]
include H

theorem fo_eval {p : Formula} (m : Matrix false p) {σ : ℕ → X → U}
    (e : ∀i, Term Γ (σ i)) : FO V Γ (fun z => evaluateL V (fun i => σ i z) p) := by
  have fixed {X : Type} {Γ : Set (X → U)} {σ : ℕ → X → U}
      (e : ∀i, Term Γ (σ i)) (i j : ℕ) :
      Term (up Γ id) (fun z : X × U => update (fun k => σ k z.1) i z.2 j) := by
    by_cases h : j=i
    · subst j;simp only [update_self];exact .snd _ _
    simp only [update_of_ne h];exact (e _).fst _
  induction m generalizing X with
  | eq i j => exact .small (Def.eq (e i) (e j))
  | mem i j => exact .small (Def.mem (e i) (e j))
  | neg _ ih => exact .neg (ih e)
  | both _ _ ih jh => exact .both (ih e) (jh e)
  | exists' i _ _ ih =>
    simp only [evaluateL]
    apply foSome
    exact (H.read_L (.snd _ _)).first.both (ih (fixed e i))
  | @bd p i j _ _ ih =>
    simp only [bounded,bel,evaluateL]
    apply foSome
    exact (H.read_L (.snd _ _)).first.both
      ((FO.small (Def.mem (fixed e i i) (fixed e i j))).both (ih (fixed e i)))

theorem class_induction {P : Obj V → Prop} (d : FO (inL V) {id} P)
    (s : ∀x, (∀y, Mem (inL V) y x → P y) → P x) : ∀x, P x := by
  letI : Nonempty (Obj V) := ⟨⟨_,H.kp.inL_ord H.ord⟩⟩
  obtain ⟨p,m,_,σ,t⟩ := induction_slots d
  let ρ := fun i => (σ i).val
  let R := fun x => evaluateL V (update ρ 0 x) p
  have k : FO V {id} R := by
    apply H.fo_eval m (σ:=fun i x => update ρ 0 x i)
    intro i
    by_cases e : i=0
    · subst i;simp only [update_self];exact ident
    simp only [update_of_ne e];exact .const _
  have e (x : Obj V) : R x.val ↔ P x := by
    have r : (fun i => (update σ 0 x i).val)=update ρ 0 x.val := by
      funext j
      by_cases h : j=0 <;> simp [ρ,h]
    unfold R
    rw [←r]
    exact (class_eval m _).trans (t x)
  have h : ∀x, InL V x → R x := by
    refine H.kp.induction ((H.read_L ident).first.imp k) ?_
    intro x ih u
    exact (e ⟨x,u⟩).mpr (s _ (fun y m => (e y).mp (ih y.val m y.property)))
  exact fun x => (e x).mp (h _ x.property)

#print axioms class_induction
end Core
end
end GapStudy.Separation
