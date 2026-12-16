import ZThree.DoubleRanks

/-! A loose assignment of three object coordinates to each slot.
The definability lemmas work uniformly even on ill-typed inputs.
Correctness on typed inputs will be established separately. -/
namespace GapStudy.ThreeSort.Double
open Function Local Local.Obj Local.Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {r n j : ℕ} {P Q : Obj D → Prop} {a b t x y : Obj D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}

structure Fields (D : Basis M) where
  n : ℕ → Obj D
  r : ℕ → Obj D
  f : ℕ → Obj D

namespace Fields
def bind (s : Fields D) : Kind → Obj D → Fields D
  | .num, x => { s with n := cons s.n x }
  | .real, x => { s with r := cons s.r x }
def top (s : Fields D) (a : Obj D) := {s with f := cons s.f a}

def Given (W : Scope D) (τ : Input D X) (s : X → Fields D) :=
  ∀ i, Mark W τ (fun x => (s x).n i) ∧ Mark W τ (fun x => (s x).r i) ∧
    Mark W τ (fun x => (s x).f i)

def Bounded (t : Obj D) (s : Fields D) := ∀ i, mem (s.n i) t ∧ mem (s.r i) t ∧ mem (s.f i) t

variable {s : X → Fields D} {z : X → Obj D}

omit [OrderedBasis D] in
theorem Given.pull (h : Given W τ s) (e : Subst W υ τ π) : Given W υ (s ∘ π) :=
  fun i => ⟨e.pull (h i).1,e.pull (h i).2.1,e.pull (h i).2.2⟩

omit [OrderedBasis D] in
theorem Given.bind (h : Given W τ s) (k : Kind) (e : Mark W τ z) :
    Given W τ (fun w => (s w).bind k (z w)) := by
  intro i
  cases k with
  | num =>
    refine ⟨?_,(h i).2⟩
    cases i with
    | zero => exact e
    | succ i => exact (h i).1
  | real =>
    refine ⟨(h i).1,?_,(h i).2.2⟩
    cases i with
    | zero => exact e
    | succ i => exact (h i).2.1

omit [OrderedBasis D] in
theorem Given.top (h : Given W τ s) (e : Mark W τ z) :
    Given W τ (fun w => (s w).top (z w)) := by
  intro i
  refine ⟨(h i).1,(h i).2.1,?_⟩
  cases i with
  | zero => exact e
  | succ i => exact (h i).2.2
end Fields

namespace Frame
variable (A : Frame W)

noncomputable def domainOf : Kind → Obj D
  | .num => omegaObj D
  | .real => A.set

theorem domain_has (k : Kind) : W.has (A.domainOf k) := by
  cases k with
  | num => exact A.nums.omega
  | real => exact A.power.1

def value (s : Fields D) : Low → Prop
  | .eq i j => s.n i=s.n j
  | .rel i j k => A.rel i (s.n j) (s.n k)
  | .mem i j => mem (s.n i) (s.r j)
  | .elem i j => mem (s.r i) (s.f j)
  | .neg p => ¬value s p
  | .and p q => value s p ∧ value s q
  | .all k p => ∀ x, mem x (A.domainOf k) → value (s.bind k x) p

theorem value_plain (p : Low) {s : X → Fields D} (h : Fields.Given W τ s) :
    Plain W τ (fun x => A.value (s x) p) := by
  induction p generalizing X with
  | eq i j => exact Plain.eq (h i).1 (h j).1
  | rel i j k => exact A.test _ (h j).1 (h k).1
  | mem i j => exact Plain.mem (h i).1 (h j).2.1
  | elem i j => exact Plain.mem (h i).2.1 (h j).2.2
  | neg _ ih => exact (ih h).neg
  | and _ _ ih jh => exact (ih h).and (jh h)
  | all k p ih =>
    refine Plain.each (R:=fun w y => A.value ((s w).bind k y) p)
      false (Mark.const (A.domain_has k)) ?_
    exact ih ((h.pull (Subst.fst W τ)).bind k (Mark.snd W τ))

end Frame
#print axioms Frame.value_plain

namespace Frame
variable (A : Frame W)

noncomputable def code (ρ : Env A.view) : Fields D :=
  ⟨fun i => natObj D (ρ.n i),fun i => (ρ.r i).val,fun i => (ρ.f i).val⟩

noncomputable def input : (k : Kind) → A.view.Val k → Obj D
  | .num, n => natObj D n
  | .real, x => x.val

theorem input_mem {k : Kind} (x : A.view.Val k) : mem (A.input k x) (A.domainOf k) := by
  cases k with
  | num => exact nat_mem D x
  | real => exact x.property

theorem input_onto {k : Kind} (b : mem x (A.domainOf k)) : ∃ y, A.input k y=x := by
  cases k with
  | num => exact (numbers _).mp b
  | real => exact ⟨⟨x,b⟩,rfl⟩

theorem code_given (ρ : Env A.view) : Fields.Given W τ (fun _ => A.code ρ) :=
  fun i => ⟨Mark.const (Scope.down A.nums.omega (nat_mem D _)),
    Mark.const (Scope.down A.power.1 (ρ.r i).property),Mark.const (ρ.f i).property.1⟩

theorem code_bind (ρ : Env A.view) {k : Kind} (x : A.view.Val k) :
    A.code (ρ.bind k x)=(A.code ρ).bind k (A.input k x) := by
  cases k with
  | num =>
    refine congrArg (fun n => Fields.mk n (A.code ρ).r (A.code ρ).f) ?_
    funext i;cases i <;> rfl
  | real =>
    refine congrArg (fun r => Fields.mk (A.code ρ).n r (A.code ρ).f) ?_
    funext i;cases i <;> rfl

theorem code_top (ρ : Env A.view) (x : A.view.F) :
    A.code (ρ.top x)=(A.code ρ).top x.val := by
  refine congrArg (Fields.mk (A.code ρ).n (A.code ρ).r) ?_
  funext i;cases i <;> rfl

theorem value_iff (p : Low) (ρ : Env A.view) : A.value (A.code ρ) p ↔ p.eval ρ := by
  induction p generalizing ρ with
  | eq => exact (nat_inj D).eq_iff
  | rel => exact A.values _ _ _
  | mem | elem => rfl
  | neg _ ih => exact not_congr (ih _)
  | and _ _ ih jh => exact and_congr (ih _) (jh _)
  | all k p ih =>
    rw [value,Low.eval]
    constructor
    · intro t x
      rw [←ih,A.code_bind];exact t _ (A.input_mem x)
    intro t x h
    obtain ⟨y,rfl⟩ := A.input_onto h
    rw [←A.code_bind,ih];exact t y

end Frame
#print axioms Frame.value_iff
end GapStudy.ThreeSort.Double
