import KPLevels.Scene

/-! Translation of a low formula to a bounded test on the number
set and the real set. Family occurrences can be replaced by
bounded queries into an earlier graph. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open GapStudy.ThreeSort

def Responds (V : Relation U) (Γ : Set (X → U)) (P : X → U → Prop) :=
  ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
    ∀ f, Term Δ f → Def V Δ (fun z => P (π z) (f z))

theorem Responds.pull {P : X → U → Prop} (h : Responds V Γ P) (m : Map Δ Γ π) :
    Responds V Δ (fun y => P (π y)) :=
  fun ρ n f d => h (π ∘ ρ) (m.trans n) f d

theorem constant_response (V : Relation U) (Γ : Set (X → U)) (a : U) :
    Responds V Γ (fun _ z => Mem V z a) :=
  fun _ _ _ u => Def.mem u (.const _)

namespace Scene
variable (B : Scene V)

def eval (n r : ℕ → U) (p : ℕ → U → Prop) : Low → Prop
  | .eq i j => n i=n j
  | .rel t i j => B.program t (n i) (n j)
  | .mem i j => Mem V (n i) (r j)
  | .elem i j => p j (r i)
  | .neg q => ¬eval n r p q
  | .and q l => eval n r p q ∧ eval n r p l
  | .all .num q => ∀x, Mem V x B.H.omega → eval (ThreeSort.cons n x) r p q
  | .all .real q => ∀x, Mem V x B.D → eval n (ThreeSort.cons r x) p q

theorem eval_def [Nonempty U] (q : Low)
    {n r : ℕ → X → U} {p : ℕ → X → U → Prop}
    (n0 : ∀i, Term Γ (n i)) (r0 : ∀i, Term Γ (r i)) (p0 : ∀i, Responds V Γ (p i)) :
    Def V Γ (fun z => B.eval (fun i => n i z) (fun i => r i z) (fun i => p i z) q) := by
  induction q generalizing X with
  | eq i j => exact Def.eq (n0 i) (n0 j)
  | rel k i j => exact B.test_program _ (n0 i) (n0 j)
  | mem i j => exact Def.mem (n0 i) (r0 j)
  | elem i j => exact p0 j id (Map.refl _) _ (r0 i)
  | neg _ ih => exact (ih n0 r0 p0).neg
  | and _ _ ih jh => exact (ih n0 r0 p0).and (jh n0 r0 p0)
  | all k q ih =>
    have step (t : ℕ → X → U) (e : ∀i, Term Γ (t i)) (j) :
        Term (up Γ id) (fun z : X × U => ThreeSort.cons (fun i => t i z.1) z.2 j) := by
      cases j with
      | zero => exact .snd _ _
      | succ j => exact (e j).fst id
    cases k with
    | num =>
      simp only [eval]
      apply dAll (.const _)
      exact ih (step n n0) (fun j => (r0 j).fst id) (fun j => Responds.pull (p0 j) (Map.fst Γ id))
    | real =>
      simp only [eval]
      apply dAll (.const _)
      exact ih (fun j => (n0 j).fst id) (step r r0) (fun j => Responds.pull (p0 j) (Map.fst Γ id))

def nums (ρ : ThreeSort.Env B.model) (i : ℕ) := (ρ.n i).val
def realsOf (ρ : ThreeSort.Env B.model) (i : ℕ) := (ρ.r i).val
def families (ρ : ThreeSort.Env B.model) (i : ℕ) (z : U) := Mem V z (ρ.f i).val

theorem eval_iff (q : Low) (ρ : ThreeSort.Env B.model) :
    B.eval (B.nums ρ) (B.realsOf ρ) (B.families ρ) q ↔ q.eval ρ := by
  induction q generalizing ρ with
  | eq => exact Subtype.val_inj
  | rel k i j => exact B.program_iff _ _ _
  | mem | elem => rfl
  | neg _ ih => exact not_congr (ih ρ)
  | and _ _ ih jh => exact and_congr (ih ρ) (jh ρ)
  | all k p ih =>
    cases k with
    | num =>
      have e (x : B.model.N) : B.nums (ρ.bind .num x)=ThreeSort.cons (B.nums ρ) x.val := by
        funext i;cases i <;> rfl
      constructor
      · intro h x
        apply (ih _).mp
        rw [e x]
        exact h _ ((B.H.numbers _).mp x.property)
      intro h y m
      have z := (ih _).mpr (h ⟨y,(B.H.numbers _).mpr m⟩)
      rw [e ⟨y,(B.H.numbers _).mpr m⟩] at z;exact z
    | real =>
      have e (x : B.model.R) :
          B.realsOf (ρ.bind .real x)=ThreeSort.cons (B.realsOf ρ) x.val := by
        funext i;cases i <;> rfl
      constructor
      · intro h x
        apply (ih _).mp
        rw [e x]
        exact h _ x.property
      intro h y m
      have z := (ih _).mpr (h ⟨y,m⟩)
      rw [e ⟨y,m⟩] at z;exact z

#print axioms eval_def
#print axioms eval_iff
end Scene
end
end GapStudy.Separation
