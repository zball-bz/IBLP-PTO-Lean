import YNext.CloseHull

/-! Uniformize a definable request with two ordinal parameters
below a cut. Work only with the one old listing of the given cut. -/
namespace YNext.Inside.Hull
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HullClosure (Cut label Resources)
open Clock (Stage mark Ord brim)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


def Controlled (B : Case n) (P : Stage B→Gate B→Prop) :=
  ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄ (x : Y→Stage B) (b : Y→Gate B),
    Term Γ (mark B ∘ x) → Term Γ (code B ∘ b) → Def B.V Γ (fun z => P (x z) (b z))

theorem uniform (u : Gate B) (P : Stage B→Gate B→Prop) (d : Controlled B P)
    (total : ∀ x, x<asStage u → ∃ v, P x v)
    (mono : ∀ x, Monotone (P x)) : ∃ v, ∀ x, x<asStage u → P x v := by
  obtain ⟨C⟩ := resources B
  let f := (C.lists.pick u).val
  have g : Graph.Surj B.V f B.H.omega (code B u) := C.lists.onto u
  let Q := fun (i : B.N) (v : Gate B) =>
    ∀ x : Stage B, Graph.Entry B.V f i.val (mark B x) → P x v
  have e : Def B.V (up {nat} label) (fun z => Q z.1 z.2) := by
    refine HullTriangle.allOrd ?_
    intro Z Δ π l x b
    have h : Term {nat} (nat (V:=B.V)) := .inl rfl
    exact (Def.entry (.const _) (l.term (h.fst label)) b).imp
      (d x (Prod.snd ∘ π) b (l.term (Term.snd _ _)))
  have a (i : B.N) : ∃ v, Q i v := by
    obtain ⟨y,r,k⟩ := g.1.2 i.val ((B.H.numbers _).mp i.property)
    have b := g.range r
    obtain ⟨x,rfl⟩ := (HullTriangle.bounded B.H _).mp (B.H.height_ord.1 _ u.property.2 _ b)
    obtain ⟨v,w⟩ := total x b
    refine ⟨v,?_⟩
    intro y h
    exact (HullTriangle.mark_inj (k _ h)).symm ▸ w
  obtain ⟨v,h⟩ := C.bound Q e a (fun i _ _ l a x b => mono _ l (a x b))
  refine ⟨v,?_⟩
  intro x l
  obtain ⟨i,p⟩ := (g.2 (mark B x)).mp l
  exact h ⟨_,(B.H.numbers _).mpr (g.1.domain p)⟩ _ p

structure Request (B : Case n) where
  holds : Stage B→Stage B→Stage B→Prop
  defined : ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄ (x y z : Y→Stage B), Term Γ (mark B ∘ x) →
    Term Γ (mark B ∘ y) → Term Γ (mark B ∘ z) →
      Def B.V Γ (fun a => holds (x a) (y a) (z a))

namespace Request
variable (R : Request B)

def ok (x y : Stage B) (v : Gate B) :=
  (∃ z, R.holds x y z) → ∃ z, z<asStage v ∧ R.holds x y z

def step (u v : Gate B) := ∀ x, x<asStage u → ∀ y, y<asStage u → R.ok x y v

theorem test {x y : Y→Stage B} {v : Y→Gate B} (p : Term Γ (mark B ∘ x))
    (q : Term Γ (mark B ∘ y)) (t : Term Γ (code B ∘ v)) :
    Def B.V Γ (fun i => R.ok (x i) (y i) (v i)) := by
  refine Def.imp (HullTriangle.exOrd ?_) (HullTriangle.exOrd ?_)
  · intro Z Δ π h z k
    exact R.defined (x ∘ π) (y ∘ π) z (h.term p) (h.term q) k
  intro Z Δ π h z k
  exact (Def.mem k (h.term t)).and (R.defined (x ∘ π) (y ∘ π) z (h.term p) (h.term q) k)

theorem step_def {u v : Y→Gate B} (p : Term Γ (code B ∘ u)) (q : Term Γ (code B ∘ v)) :
    Def B.V Γ (fun i => R.step (u i) (v i)) := by
  refine HullTriangle.allOrd ?_
  intro Z Δ π h x k
  refine (Def.mem k (h.term p)).imp (HullTriangle.allOrd ?_)
  intro J Θ ρ j y l
  exact (Def.mem l ((h.trans j).term p)).imp
    (R.test (x:=x ∘ ρ) (y:=y) (v:=v ∘ π ∘ ρ) (j.term k) l ((h.trans j).term q))

theorem ok_mono (x y : Stage B) : Monotone (R.ok x y) := by
  rintro u v h w e
  obtain ⟨z,l,k⟩ := w e
  exact ⟨z,l.trans_le (show asStage u≤asStage v from h),k⟩

theorem step_mono (u : Gate B) : Monotone (R.step u) :=
  fun _ _ h a x l y b => R.ok_mono x y h (a x l y b)

theorem total (u : Gate B) : ∃ v, R.step u v := by
  apply uniform u (fun x v => ∀ y, y<asStage u → R.ok x y v)
  · intro Y Γ x v p q
    refine HullTriangle.allOrd ?_
    intro Z Δ π h y k
    exact (Def.mem k (.const (code B u))).imp
      (R.test (x:=x ∘ π) (y:=y) (v:=v ∘ π) (h.term p) k (h.term q))
  · intro x _
    apply uniform u (R.ok x)
    · exact fun _ _ y v p q => R.test (x:=fun _ => x) (y:=y) (v:=v) (.const _) p q
    · intro y _
      by_cases h : ∃ z, R.holds x y z
      · obtain ⟨z,w⟩ := h
        obtain ⟨v,l⟩ := high z
        exact ⟨v,fun _ => ⟨_,l,w⟩⟩
      exact ⟨u,fun e => (h e).elim⟩
    exact R.ok_mono x
  exact fun x _ _ l w y b => R.ok_mono x y l (w y b)
end Request
#print axioms Request.total
end
end YNext.Inside.Hull
