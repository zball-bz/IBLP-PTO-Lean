import ZThree.FirstOrdinal

/-!
Bounded formulas over membership and the canonical order. Judgments
carry both internal separation on sets and uniform low external
recognizability on parameter names. Each assertion has an actual
parameter stage even when there are further free variables.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
open OmegaY.PTO.Gap.Thin.BoundedDef (Term up)
variable {M : Model} {D : Basis M} {A B : Space D}
    {X Y Z : Type} {τ : Input D X} {υ : Input D Y} {κ : Input D Z}
    {π : Y → X} {ρ : Z → Y} {f g : X → Obj D} {P Q : X → Prop}
    {b : Bool} {r : ℕ}

def Route (υ : Input D Y) (τ : Input D X) (π : Y → X) :=
  ∀ ⦃f⦄, f ∈ τ → f ∘ π ∈ υ

theorem Route.trans (p : Route υ τ π) (q : Route κ υ ρ) : Route κ τ (π ∘ ρ) :=
  fun _ h => q (p h)

theorem Route.pull (p : Route υ τ π) (h : Term τ f) : Term υ (f ∘ π) :=
  h.comp π fun _ u => .inl (p u)

theorem Route.fst (τ : Input D X) : Route (up τ id) τ Prod.fst :=
  fun f h => .inr ⟨⟨f,h⟩,rfl⟩

theorem Route.refl (τ : Input D X) : Route τ τ id := fun _ h => h

def Carried (A : Space D) (τ : Input D X) (f : X → Obj D) :=
  ∀ {Y : Type} {Γ : Ctx M Y} {S : Y → Space D} {ι : Y → X},
    Forward Γ (fun _ => A) S → Seen Γ S τ ι → Address Γ S (f ∘ ι)

theorem Carried.weaken (p : Carried A τ f) (h : A ≤ B) : Carried B τ f :=
  fun e j => p ((Forward.fixed h).trans e) j

theorem carry (a : Term τ f) : ∃ A, Carried A τ f := by
  rcases a with h|⟨v,l⟩
  · obtain ⟨H,_⟩ := Height.empty D.B
    exact ⟨ofHeight D H,fun _ g => g _ h⟩
  obtain ⟨A,i,rfl⟩ := rep v
  refine ⟨A,?_⟩
  intro Y Γ S ι e j
  have t : f ∘ ι = fun _ => place A i := funext fun _ => l _
  rw [t]
  exact (Address.fixed ⟨i,rfl⟩).up e

theorem column_term [Adequate D] (h : Term τ f) {a : Obj D} {σ : Obj D → X}
    (p : ∀ g ∈ τ, Column a (g ∘ σ)) : Column a (f ∘ σ) := by
  rcases h with h|⟨v,l⟩
  · exact p _ h
  rw [show f ∘ σ = fun _ => v from funext fun _ => l _]
  exact Column.const _ _

variable [Adequate D]
structure Small (τ : Input D X) (P : X → Prop) : Prop where
  cost : Cost false 0 τ P
  filter : ∀ {a : Obj D} {σ : Obj D → X},
    (∀ g ∈ τ, Column a (g ∘ σ)) → Filtered a (P ∘ σ)

theorem Small.read (p : Small τ P) (b : Bool) (r : ℕ) : Cost b r τ P := by
  obtain ⟨A,k⟩ := p.cost
  exact ⟨A,fun s m h => (zero.mp (k s m h)).toDef _ _⟩

theorem Small.congr (p : Small τ P) (h : ∀ x, P x ↔ Q x) : Small τ Q :=
  (show P=Q from funext fun _ => propext (h _)) ▸ p

theorem Small.comp (p : Small τ P) (m : Route υ τ π) : Small υ (P ∘ π) :=
  ⟨p.cost.comp π (fun _ a => m a),fun {_ σ} q => p.filter (σ:=π ∘ σ) (fun _ h => q _ (m h))⟩

theorem Small.neg (p : Small τ P) : Small τ (fun x => ¬ P x) :=
  ⟨(p.read true 0).neg,fun h => (p.filter h).neg⟩

theorem Small.and (p : Small τ P) (q : Small τ Q) : Small τ (fun x => P x ∧ Q x) :=
  ⟨p.cost.and q.cost,fun h => (p.filter h).and (q.filter h)⟩

theorem Small.or (p : Small τ P) (q : Small τ Q) : Small τ (fun x => P x ∨ Q x) :=
  (p.neg.and q.neg).neg.congr fun _ => by tauto

theorem Small.imp (p : Small τ P) (q : Small τ Q) : Small τ (fun x => P x → Q x) :=
  (p.and q.neg).neg.congr fun _ => by tauto

theorem Small.iff (p : Small τ P) (q : Small τ Q) : Small τ (fun x => P x ↔ Q x) :=
  ((p.imp q).and (q.imp p)).congr fun _ => iff_iff_implies_and_implies.symm

theorem Small.atomic {R : Obj D → Obj D → Prop} (h : Atom D R)
    (d : ∀ {Y : Type} {Γ : Ctx M Y} {S : Y → Space D} {x y : Y → Obj D},
      Visible Γ S → Address Γ S x → Address Γ S y → Simple Γ (fun w => R (x w) (y w)))
    (a : Term τ f) (c : Term τ g) : Small τ (fun x => R (f x) (g x)) := by
  obtain ⟨A,l⟩ := carry a
  obtain ⟨B,m⟩ := carry c
  obtain ⟨C,i,j⟩ := Space.common A B
  exact ⟨⟨C,fun s e t => (d s (l.weaken i e t) (m.weaken j e t)).toDef _ _⟩,
    fun p => Column.test h (column_term a p) (column_term c p)⟩

theorem Small.eq (a : Term τ f) (c : Term τ g) : Small τ (fun x => f x=g x) :=
  atomic (Atom.eq D) (fun _ p q => p.eq q) a c
theorem Small.mem (a : Term τ f) (c : Term τ g) : Small τ (fun x => Obj.mem (f x) (g x)) :=
  atomic (Atom.mem D) Address.mem a c
theorem Small.before (a : Term τ f) (c : Term τ g) : Small τ (fun x => Obj.before (f x) (g x)) :=
  atomic (Atom.earlier D) Address.before a c

theorem Small.separate {P : Obj D → Prop} (h : Small (OneArg D) P) (a : Obj D) :
    Filtered a P := h.filter (σ:=id) (by rintro _ rfl;exact Column.id a)

theorem Small.bounded (h : OmegaY.PTO.Gap.Thin.BoundedDef.Def (relation D) τ P) :
    Small τ P := ⟨cost_of_bounded h _ _,fun p => read_bounded h _ p⟩

#print axioms Small.bounded
#print axioms Small.before
end GapStudy.ThreeSort.Local.Obj
