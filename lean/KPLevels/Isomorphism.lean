import KPLevels.InnerUncountable

/-! Transfer for a bijection of the number sorts and equality
of their represented predicate domains under pullback. This will
be applied to the old reals and not to the full ambient ones. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g i j k l m n o p q r s t u v w x y z η : U}
open Formula
variable {J : Type} {T : Relation J} {D : (U → Prop) → Prop} {E : (J → Prop) → Prop}

structure SameLanguage (V : Relation U) (T : Relation J) (e : U ≃ J) : Prop where
  rel : ∀ k x y, V k x y ↔ T k (e x) (e y)

namespace SameLanguage
variable {e : U ≃ J} (h : SameLanguage V T e)
include h

theorem formulas (q : Formula) (u : ∀P, E P ↔ D (P ∘ e))
    {σ : ℕ → U} {τ : ℕ → J} {ρ : ℕ → U → Prop} {η : ℕ → J → Prop}
    (s : ∀i, e (σ i)=τ i) (t : ∀i, ρ i=η i ∘ e) :
    q.Real V D σ ρ ↔ q.Real T E τ η := by
  induction q generalizing σ τ ρ η with
  | eq i j => rw [Real,Real,←s,←s,e.injective.eq_iff]
  | rel k i j => rw [Real,Real,h.rel,s,s]
  | mem i j => rw [Real,Real,t,comp_apply,s]
  | neg _ ih => exact not_congr (ih s t)
  | and _ _ ih jh => exact and_congr (ih s t) (jh s t)
  | ex i p ih =>
    have l (x) (j) : e (update σ i x j)=update τ i (e x) j := by
      by_cases m : j=i <;> simp [m,s]
    constructor
    · rintro ⟨x,r⟩
      exact ⟨_,(ih (l x) t).mp r⟩
    rintro ⟨x,r⟩
    obtain ⟨y,rfl⟩ := e.surjective x
    exact ⟨_,(ih (l y) t).mpr r⟩
  | exSet i p ih =>
    have l (P : J → Prop) (j) : update ρ i (P ∘ e) j=update η i P j ∘ e := by
      by_cases m : j=i <;> simp [m,t]
    constructor
    · rintro ⟨P,k,r⟩
      let Q := P ∘ e.symm
      have p : Q ∘ e = P := by funext x;simp [Q]
      refine ⟨Q,(u _).mpr (by rw [p];exact k),(ih s (l Q)).mp ?_⟩
      rw [p];exact r
    rintro ⟨P,k,r⟩
    exact ⟨P ∘ e,(u P).mp k,(ih s (l _)).mpr r⟩

theorem valid (u : ∀P, E P ↔ D (P ∘ e)) {q : Formula} (p : Valid V D q) : Valid T E q := by
  intro τ η g
  exact (h.formulas q u (σ:=e.symm ∘ τ) (ρ:=fun j => η j ∘ e)
    (fun j => e.apply_symm_apply (τ j)) (fun _ => rfl)).mp
      (p _ _ (fun j => (u _).mp (g j)))

theorem head (m : Head.Model V) : Head.Model T :=
  Head.model_iff.mp fun p t => h.valid (D:=fun _ => True) (fun _ => Iff.rfl)
    (Head.model_iff.mpr m p t)

theorem run (p : BareRun.Binary) (a x y : U) :
    p.eval V a x y ↔ p.eval T (e a) (e x) (e y) := by
  let σ := histEnv a x y
  have z : EdgeCode.Sat V (p.form 0 1 2) σ ↔ EdgeCode.Sat T (p.form 0 1 2) (e ∘ σ) :=
    h.formulas _ (fun _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl)
  exact (p.read (σ:=σ) (V:=V) (D:=fun _ => True) (ζ:=fun _ _ => False) 0 1 2).symm.trans
    (z.trans (p.read 0 1 2))

#print axioms valid
#print axioms run
end SameLanguage
end
end GapStudy.Separation
