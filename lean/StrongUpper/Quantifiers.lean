import StrongUpper.Names

/-! Auxiliary quantification over the lower sorts with old terms.
Relative formulas use their own encoded contexts. -/
namespace GapStudy.GapNext.StrongUpper
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open scoped Classical
noncomputable section
variable {B : Scene} {m n : ℕ}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
open Language
open Inner (Unary Relation)
open _root_.GapStudy.GapNext.StrongUpper.Clock (Stage mark slot)
variable {x y z : Y→B.O} {i j : Fin m} {a b c t u v w : B.O} {π : Z→Y}
variable {V : Channel B} {P Q : Claim B}
    {f g : B.O→B.O} {p q : B.O→B.N} {u₀ v₀ : B.O→B.R}

abbrev NTerm (B : Scene) (Γ : Set (Y→B.U)) (i : Y→B.N) := Object B Γ (B.number ∘ i)
abbrev RTerm (B : Scene) (Γ : Set (Y→B.U)) (x : Y→B.R) := Object B Γ (fun w => (x w).val)

theorem on_real {P : Y→B.R→Prop}
    (h : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
        ∀ x : Z→B.R, RTerm B Δ x → Def B.H Δ (fun z => P (π z) (x z))) :
    Def B.H Γ (fun y => ∃ x : B.R, P y x) := by
  have d : Def B.H Γ (fun y => ∃ z : B.O, P y (B.name z)) :=
    exObj fun _ l x g => h _ l (B.name ∘ x) (name_visible g)
  exact d.congr fun _ => ⟨fun ⟨_,m⟩ => ⟨_,m⟩,fun ⟨z,m⟩ => ⟨z.val,by rw [Scene.name_eq];exact m⟩⟩

theorem each_real {P : Y→B.R→Prop}
    (h : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
        ∀ x : Z→B.R, RTerm B Δ x → Def B.H Δ (fun z => P (π z) (x z))) :
    Def B.H Γ (fun y => ∀ x : B.R, P y x) :=
  (on_real (P:=fun y x => ¬P y x) (fun _ l _ k => (h _ l _ k).neg)).neg.congr fun _ => by simp

theorem on_num {P : Y→B.N→Prop}
    (h : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
        ∀ x : Z→B.N, NTerm B Δ x → Def B.H Δ (fun z => P (π z) (x z))) :
    Def B.H Γ (fun y => ∃ x : B.N, P y x) :=
  exNum fun _ e i v => h _ e i (numeral v)

theorem each_num {P : Y→B.N→Prop}
    (h : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
        ∀ x : Z→B.N, NTerm B Δ x → Def B.H Δ (fun z => P (π z) (x z))) :
    Def B.H Γ (fun y => ∀ x : B.N, P y x) :=
  allNum fun _ e i v => h _ e i (numeral v)

theorem Relative.exObj {P : Channel B→B.O→B.O→Prop}
    (h : ∀ f x, Named f → Named x → Relative (fun T z => P T (f z) (x z))) :
    Relative (fun T x => ∃ y, P T x y) :=
  Relative.existsOld (h _ _ (named_fst B) (named_snd B))

theorem Relative.exNum {P : Channel B→B.O→B.N→Prop}
    (h : ∀ f i, Named f → NumName i → Relative (fun T z => P T (f z) (i z))) :
    Relative (fun T x => ∃ y, P T x y) := by
  have a : Relative (fun T x => ∃ y, P T x (B.decode y)) :=
    Relative.exObj (fun f x u v => h f _ u ((decode_named B).compose v))
  exact a.congr fun _ _ => ⟨fun ⟨_,m⟩ => ⟨_,m⟩,
    fun ⟨z,m⟩ => ⟨B.number z,by rw [Scene.decode_eq];exact m⟩⟩

theorem Relative.exReal {P : Channel B→B.O→B.R→Prop}
    (h : ∀ f x, Named f → RealName x → Relative (fun T z => P T (f z) (x z))) :
    Relative (fun T x => ∃ y, P T x y) := by
  have a : Relative (fun T x => ∃ y, P T x (B.name y)) :=
    Relative.exObj (fun f x u v => h f _ u ((real_named B).compose v))
  exact a.congr fun _ _ => ⟨fun ⟨_,m⟩ => ⟨_,m⟩,
    fun ⟨z,m⟩ => ⟨z.val,by rw [Scene.name_eq];exact m⟩⟩

theorem Relative.allNum {P : Channel B→B.O→B.N→Prop}
    (h : ∀ f i, Named f → NumName i → Relative (fun T z => P T (f z) (i z))) :
    Relative (fun T x => ∀ y, P T x y) :=
  (Relative.exNum (P:=fun T x y => ¬P T x y) (fun _ _ u v => (h _ _ u v).neg)).neg.congr
    fun _ _ => by simp

theorem Relative.allReal {P : Channel B→B.O→B.R→Prop}
    (h : ∀ f x, Named f → RealName x → Relative (fun T z => P T (f z) (x z))) :
    Relative (fun T x => ∀ y, P T x y) :=
  (Relative.exReal (P:=fun T x y => ¬P T x y) (fun _ _ u v => (h _ _ u v).neg)).neg.congr
    fun _ _ => by simp

#print axioms Relative.exReal
#print axioms each_real
end
end GapStudy.GapNext.StrongUpper
