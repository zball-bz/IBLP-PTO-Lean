import OneYTruth.Gap.BoundedSep
import OneYTruth.Gap.PacketMin
import OneYTruth.Gap.BoundedFiber
import OneYTruth.Gap.HeadBackground

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


/-! The bounded formulas are precisely the pure bounded matrices
of the pinned calculus with free set parameters. Full induction
uses their finitary first-order closure. Only bounded formulas may
be substituted into the two Kripke–Platek schemes below. -/
abbrev Relation (U : Type) := ℕ → U → U → Prop

/-- Finitary first-order tests with any fixed set parameters.
Neither infinitary disjunction nor truth for an input code is a rule. -/
inductive FO (V : Relation U) : {X : Type} → Set (X → U) → (X → Prop) → Prop where
  | small {X : Type} {Γ : Set (X → U)} {P : X → Prop} : Def V Γ P → FO V Γ P
  | neg {X : Type} {Γ : Set (X → U)} {P : X → Prop} : FO V Γ P → FO V Γ (fun u => ¬P u)
  | both {X : Type} {Γ : Set (X → U)} {P Q : X → Prop} :
      FO V Γ P → FO V Γ Q → FO V Γ (fun u => P u ∧ Q u)
  | some {X : Type} {Γ : Set (X → U)} {P : X × U → Prop} :
      FO V (up Γ id) P → FO V Γ (fun u => ∃ v, P (u,v))

/-- The disjunction and bounded quantifier closure of level one
will be proved from the schemes. This starting form is strict. -/
def E1 (V : Relation U) (Γ : Set (X → U)) (P : X → Prop) :=
  ∃ B : X × U → Prop, Def V (up Γ id) B ∧ ∀ x, P x ↔ ∃ y, B (x,y)

def A1 (V : Relation U) (Γ : Set (X → U)) (P : X → Prop) :=
  E1 V Γ (fun x => ¬P x)

def E2 (V : Relation U) (Γ : Set (X → U)) (P : X → Prop) :=
  ∃ B : X × U → Prop, A1 V (up Γ id) B ∧ ∀ x, P x ↔ ∃ y, B (x,y)

def Separated (V : Relation U) (a : U) (P : U → Prop) :=
  ∃ b, ∀ x, Mem V x b ↔ Mem V x a ∧ P x

def Collected (V : Relation U) (a : U) (P : U × U → Prop) :=
  (∀ x, Mem V x a → ∃ y, P (x,y)) →
  ∃ b, ∀ x, Mem V x a → ∃ y, Mem V y b ∧ P (x,y)

def Sep1 (V : Relation U) (a : U) :=
  ∀ P, E1 V {id} P → Separated V a P
def Sep2 (V : Relation U) (a : U) :=
  ∀ P, E2 V {id} P → Separated V a P
def Delta2 (V : Relation U) (a : U) :=
  ∀ P Q, E2 V {id} P → E2 V {id} Q →
    (∀ x, Mem V x a → (P x ↔ ¬Q x)) → Separated V a P

/-- The part of KP used here. An inductive set, when needed, will
be given separately. The model may be ill-founded externally. -/
structure KP (V : Relation U) : Prop where
  basic : ∀ p, Basic true p → Valid V (fun _ => True) p
  collection : ∀ {P : U × U → Prop}, Def V (up {id} id) P → ∀ a, Collected V a P
  induction : ∀ {P : U → Prop}, FO V {id} P →
    (∀ x, (∀ y, Mem V y x → P y) → P x) → ∀ x, P x

theorem ident : Term {id} (id : U → U) := .inl rfl

theorem one_map (a : Term Γ f) : Map Γ {id} f := by
  rintro _ rfl
  exact a

theorem add_map (m : Map Δ Γ π) {k : Y → U} (u : Term Δ k) :
    Map Δ (up Γ id) (fun y => (π y,k y)) := by
  rintro _ (rfl|⟨x,rfl⟩)
  · exact u
  exact m _ x.property

theorem extend_map (m : Map Δ Γ π) : Map (up Δ id) (up Γ id)
    (fun z => (π z.1,z.2)) :=
  add_map (m.trans (Map.fst Δ id)) (.snd _ _)

theorem FO.congr (h : FO V Γ P) (e : ∀ x, P x ↔ Q x) : FO V Γ Q :=
  (funext fun x => propext (e x)) ▸ h

theorem FO.comp (h : FO V Γ P) (m : Map Δ Γ π) : FO V Δ (P ∘ π) := by
  induction h generalizing Y with
  | small u => exact .small (u.comp _ m)
  | neg _ ih => exact .neg (ih m)
  | both _ _ c d => exact .both (c m) (d m)
  | some _ ih => exact .some (ih (extend_map m))

theorem FO.all {B : X × U → Prop} (h : FO V (up Γ id) B) :
    FO V Γ (fun x => ∀ y, B (x,y)) := h.neg.some.neg.congr fun _ => by simp

theorem FO.imp (p : FO V Γ P) (q : FO V Γ Q) : FO V Γ (fun x => P x → Q x) :=
  (p.both q.neg).neg.congr fun _ => by tauto

#print axioms FO.comp
#print axioms FO.all

end
end GapStudy.Separation
