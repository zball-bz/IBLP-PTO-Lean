import ZThree.Levy

/-!
Finite parameter support for class-level predicates. It suffices
to name one stage on which all fixed parameters are available.
The indicated complexity is the cost of a uniform external reading,
not an internal separation axiom for the predicate.
-/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
open Function Space
variable {M : Model} {D : Basis M} {A B C : Space D}
    {X Y Z : Type} {Γ : Ctx M X} {Δ : Ctx M Y} {π : Y → X}
    {S T U : X → Space D} {r : ℕ} {b : Bool}

theorem Space.Forward.trans (p : Forward Γ S T) (q : Forward Γ T U) : Forward Γ S U := by
  obtain ⟨E,e,a⟩ := p.graph
  obtain ⟨F,f,k⟩ := q.graph
  let R := fun w x z => ∃ y, E w x y ∧ F w y z
  refine ⟨fun _ => Space.le_trans (p.le _) (q.le _),R,⟨?_⟩,fun w => (a w).compose (k w)⟩
  intro Y Δ π m x z h l
  refine exR ?_
  intro Z Θ ρ n y t
  exact (e.test (m.trans n) (n.real h) t).and (f.test (m.trans n) t (n.real l))

namespace Obj

abbrev Input (D : Basis M) (X : Type) := Set (X → Obj D)

def Seen (Γ : Ctx M X) (S : X → Space D) (τ : Input D Y) (ι : X → Y) :=
  ∀ f ∈ τ, Address Γ S (f ∘ ι)

variable {τ : Input D Y} {υ : Input D X} {ι : X → Y}
    {P Q : Y → Prop} {j : Z → X} {Θ : Ctx M Z}

theorem Seen.comp (p : Seen Γ S τ ι) (m : Map Θ Γ j) : Seen Θ (S ∘ j) τ (ι ∘ j) :=
  fun f h => (p f h).comp m

theorem Seen.up (p : Seen Γ S τ ι) (h : Forward Γ S T) : Seen Γ T τ ι :=
  fun f l => (p f l).up h

def Uses (A : Space D) (b : Bool) (r : ℕ) (τ : Input D Y) (P : Y → Prop) :=
  ∀ {X : Type} {Γ : Ctx M X} {S : X → Space D} {ι : X → Y}, Visible Γ S →
    Forward Γ (fun _ => A) S → Seen Γ S τ ι → Def b r Γ (P ∘ ι)

def Cost (b : Bool) (r : ℕ) (τ : Input D Y) (P : Y → Prop) :=
  ∃ A, Uses A b r τ P

theorem Uses.weaken (p : Uses A b r τ P) (w : A ≤ B) : Uses B b r τ P :=
  fun v f t => p v ((Forward.fixed w).trans f) t

theorem Cost.congr (p : Cost b r τ P) (h : ∀ y, P y ↔ Q y) : Cost b r τ Q :=
  (show P=Q from funext fun _ => propext (h _)) ▸ p

theorem Cost.neg (p : Cost b r τ P) : Cost (!b) r τ (fun y => ¬P y) := by
  obtain ⟨A,k⟩ := p
  exact ⟨A,fun s m h => (k s m h).neg⟩

theorem Cost.and (p : Cost b r τ P) (q : Cost b r τ Q) :
    Cost b r τ (fun y => P y ∧ Q y) := by
  obtain ⟨A,h⟩ := p
  obtain ⟨B,k⟩ := q
  obtain ⟨C,a,l⟩ := Space.common A B
  exact ⟨C,fun s m e => ((h.weaken a) s m e).and ((k.weaken l) s m e)⟩

theorem Cost.or (p : Cost b r τ P) (q : Cost b r τ Q) :
    Cost b r τ (fun y => P y ∨ Q y) := by
  obtain ⟨A,h⟩ := p
  obtain ⟨B,k⟩ := q
  obtain ⟨C,a,l⟩ := Space.common A B
  exact ⟨C,fun s m e => ((h.weaken a) s m e).or ((k.weaken l) s m e)⟩

theorem Cost.weaken {i : ℕ} (p : Cost b r τ P) (h : r ≤ i) : Cost b i τ P := by
  obtain ⟨A,k⟩ := p
  exact ⟨A,fun s m e => (k s m e).weaken h⟩

theorem Cost.shift (p : Cost b r τ P) (c : Bool) : Cost c (r+1) τ P := by
  obtain ⟨A,k⟩ := p
  exact ⟨A,fun s m e => (k s m e).shift c⟩

theorem Cost.comp (p : Cost b r τ P) (ι : X → Y)
    (h : ∀ f ∈ τ, f ∘ ι ∈ υ) : Cost b r υ (P ∘ ι) := by
  obtain ⟨A,k⟩ := p
  exact ⟨A,fun {_ _ _ g} s m e => k (ι:=ι ∘ g) s m (fun f l => e _ (h _ l))⟩

def OneArg (D : Basis M) : Input D (Obj D) := {id}
def TwoArgs (D : Basis M) : Input D (Obj D × Obj D) := {Prod.fst,Prod.snd}

def Unary (b : Bool) (r : ℕ) (P : Obj D → Prop) := Cost b r (OneArg D) P
def Binary (b : Bool) (r : ℕ) (R : Obj D → Obj D → Prop) :=
  Cost b r (TwoArgs D) (fun w => R w.1 w.2)

theorem seen_one {x : X → Obj D} (h : Address Γ S x) : Seen Γ S (OneArg D) x := by
  rintro _ rfl
  exact h

theorem seen_two {x y : X → Obj D} (h : Address Γ S x) (k : Address Γ S y) :
    Seen Γ S (TwoArgs D) (fun w => (x w,y w)) := by
  rintro _ (rfl|rfl)
  · exact h
  exact k

end Obj
#print axioms Obj.Cost.and
#print axioms Obj.Cost.comp
end GapStudy.ThreeSort.Local
