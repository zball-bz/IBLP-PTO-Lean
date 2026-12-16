import ZThree.Scope

/-!
An explicit support for constants and a stage-sensitive variant
of bounded separation. The single interface is valid in the
whole class and in an arbitrary limit segment.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space Window
open OmegaY.PTO.Gap.Thin.BoundedDef (Term up)
variable {M : Model} {D : Basis M} {U : Scope D} {S : Space D}
    {X Y Z : Type} {τ : Input D X} {υ : Input D Y} {κ : Input D Z}
    {π : Y → X} {ρ : Z → Y} {f g : X → Obj D} {P Q : X → Prop}
    {b : Bool} {r : ℕ}

def Mark (U : Scope D) (τ : Input D X) (f : X → Obj D) :=
  f ∈ τ ∨ ∃ v, U.has v ∧ ∀ x, f x=v

theorem Mark.const {v : Obj D} (h : U.has v) : Mark U τ (fun _ => v) :=
  .inr ⟨_,h,fun _ => rfl⟩

theorem constant (v : Obj D) : Mark .all τ (fun _ => v) := Mark.const trivial

theorem Mark.term (h : Mark U τ f) : Term τ f := h.imp_right fun ⟨v,_,t⟩ => ⟨v,t⟩

theorem Mark.comp (h : Mark U τ f) (m : Route υ τ π) : Mark U υ (f ∘ π) :=
  h.imp (fun p => m p) fun ⟨v,p,t⟩ => ⟨v,p,fun _ => t _⟩

theorem Route.mark (m : Route υ τ π) (h : Mark U τ f) : Mark U υ (f ∘ π) := h.comp m
theorem Mark.fst (h : Mark U τ f) : Mark U (up τ id) (fun w => f w.1) := h.comp (.fst _)
theorem Mark.snd (U : Scope D) (τ : Input D X) :
    Mark U (up τ id) (fun w => w.2) := .inl (.inl rfl)
theorem Mark.id (U : Scope D) : Mark U (OneArg D) id := .inl rfl
theorem Mark.left (U : Scope D) : Mark U (TwoArgs D) Prod.fst := .inl (.inl rfl)
theorem Mark.right (U : Scope D) : Mark U (TwoArgs D) Prod.snd := .inl (.inr rfl)

variable [Adequate D]

def LocalCut (U : Scope D) (τ : Input D X) (P : X → Prop) : Prop :=
  match U with
  | .all => True
  | .atLimit S _ => ∀ {a : Obj D} {σ : Obj D → X},
    Inside S a → (∀ g ∈ τ, Col S a (g ∘ σ)) → Cut S a (P ∘ σ)

structure Fast (U : Scope D) (τ : Input D X) (P : X → Prop) : Prop where
  small : Small τ P
  bound : LocalCut U τ P

theorem all_fast (h : Small τ P) : Fast .all τ P := ⟨h,trivial⟩

theorem Fast.congr (h : Fast U τ P) (e : ∀ x, P x ↔ Q x) : Fast U τ Q :=
  (show P=Q from funext fun _ => propext (e _)) ▸ h

theorem Fast.comp (p : Fast U τ P) (m : Route υ τ π) : Fast U υ (P ∘ π) := by
  refine ⟨p.small.comp m,?_⟩
  cases U with
  | all => trivial
  | atLimit S l =>
    intro a σ h q
    exact p.bound (σ:=π ∘ σ) h fun _ u => q _ (m u)

theorem Fast.and (p : Fast U τ P) (q : Fast U τ Q) : Fast U τ (fun x => P x ∧ Q x) := by
  refine ⟨p.small.and q.small,?_⟩
  cases U with
  | all => trivial
  | atLimit S l =>
    intro a σ h k
    exact (p.bound h k).and l h (q.bound h k)

theorem Fast.neg (p : Fast U τ P) : Fast U τ (fun x => ¬ P x) := by
  refine ⟨p.small.neg,?_⟩
  cases U with
  | all => trivial
  | atLimit S l =>
    intro a σ h k
    exact (p.bound h k).neg l h

theorem Fast.or (p : Fast U τ P) (q : Fast U τ Q) : Fast U τ (fun x => P x ∨ Q x) :=
  (p.neg.and q.neg).neg.congr fun _ => by tauto

theorem Fast.imp (p : Fast U τ P) (q : Fast U τ Q) : Fast U τ (fun x => P x → Q x) :=
  (p.and q.neg).neg.congr fun _ => by tauto

theorem Fast.iff (p : Fast U τ P) (q : Fast U τ Q) : Fast U τ (fun x => P x ↔ Q x) :=
  ((p.imp q).and (q.imp p)).congr fun _ => iff_iff_implies_and_implies.symm

theorem Mark.col {l : Limit S} {a : Obj D} {σ : Obj D → X} (h : Mark (.atLimit S l) τ f)
    (d : Inside S a) (p : ∀ g ∈ τ, Col S a (g ∘ σ)) : Col S a (f ∘ σ) := by
  rcases h with e|⟨v,t,k⟩
  · exact p _ e
  rw [show f ∘ σ = fun _ => v from funext fun _ => k _]
  exact Col.const l d t

theorem Fast.atomic {R : Obj D → Obj D → Prop} (p : Atom D R)
    (a : Mark U τ f) (k : Mark U τ g) (q : Small τ (fun x => R (f x) (g x))) :
    Fast U τ (fun x => R (f x) (g x)) := by
  refine ⟨q,?_⟩
  cases U with
  | all => trivial
  | atLimit S l =>
    intro b σ h v
    exact Col.test l p (a.col h v) (k.col h v)

theorem Mark.eq (a : Mark U τ f) (c : Mark U τ g) : Fast U τ (fun x => f x=g x) :=
  Fast.atomic (Atom.eq D) a c (Small.eq a.term c.term)
theorem Mark.mem (a : Mark U τ f) (c : Mark U τ g) : Fast U τ (fun x => Obj.mem (f x) (g x)) :=
  Fast.atomic (Atom.mem D) a c (Small.mem a.term c.term)
theorem Mark.before (a : Mark U τ f) (c : Mark U τ g) :
    Fast U τ (fun x => Obj.before (f x) (g x)) :=
  Fast.atomic (Atom.earlier D) a c (Small.before a.term c.term)

def Slice (U : Scope D) (a : Obj D) (P : Obj D → Prop) :=
  ∃ u, U.has u ∧ ∀ x, mem x u ↔ mem x a ∧ P x

theorem Fast.sep {P : Obj D → Prop} {a : Obj D}
    (p : Fast U (OneArg D) P) (h : U.has a) : Slice U a P := by
  cases U with
  | all =>
    obtain ⟨u,b⟩ := p.small.separate a
    exact ⟨u,trivial,b⟩
  | atLimit S l =>
    exact p.bound (σ:=id) h (by rintro _ rfl;exact Col.id l h)

#print axioms Fast.sep
#print axioms Mark.before
end GapStudy.ThreeSort.Local.Obj
