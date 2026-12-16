import ZThree.LowArithmetic

/-!
A context describes exactly which number, real and family components
are visible to a uniform formula. Parameters of the model may also
be named. The variable lifting operations use the upstream SetTree
contexts on each individual sort.
-/
namespace GapStudy.ThreeSort

open OmegaY.PTO.Gap.SetTree (Term along)
open OmegaY.PTO.Gap
open Function
variable {M : Model} {X Y Z : Type}

def Env.pullN (ρ : Env M) (u : ℕ → ℕ) : Env M := {ρ with n := ρ.n ∘ u}

def Low.renameN (u : ℕ → ℕ) : Low → Low
  | .eq i j => .eq (u i) (u j)
  | .rel p i j => .rel p (u i) (u j)
  | .mem i j => .mem (u i) j
  | .elem i j => .elem i j
  | .neg p => .neg (p.renameN u)
  | .and p q => .and (p.renameN u) (q.renameN u)
  | .all .real p => .all .real (p.renameN u)
  | .all .num p => .all .num (p.renameN (Env.lift u))

theorem Low.renameN_eval (p : Low) (u : ℕ → ℕ) (ρ : Env M) :
    (p.renameN u).eval ρ ↔ p.eval (ρ.pullN u) := by
  induction p generalizing ρ u with
  | neg _ ih => exact not_congr (ih _ _)
  | and _ _ ih jh => exact and_congr (ih _ _) (jh _ _)
  | all k p ih =>
    cases k with
    | real =>
      rw [renameN,eval,eval]
      exact forall_congr' fun x => ih u (ρ.bind .real x)
    | num =>
      rw [renameN,eval,eval]
      refine forall_congr' fun x => (ih (Env.lift u) (ρ.bind .num x)).trans ?_
      have e : cons ρ.n x ∘ Env.lift u = cons (ρ.n ∘ u) x := by
        funext j
        cases j <;> rfl
      simp [Env.pullN,Env.bind,e]
  | _ => rfl

def Front.renameN (u : ℕ → ℕ) : Front → Front
  | .leaf p => .leaf (p.renameN u)
  | .bind b p => .bind b (p.renameN u)
def Front.renameR (u : ℕ → ℕ) : Front → Front
  | .leaf p => .leaf (p.renameR u)
  | .bind b p => .bind b (p.renameR u)

theorem Front.renameN_eval (p : Front) (u : ℕ → ℕ) (ρ : Env M) :
    (p.renameN u).eval ρ ↔ p.eval (ρ.pullN u) := by
  induction p generalizing ρ with
  | leaf p => exact p.renameN_eval _ _
  | bind b p ih => exact qcongr b fun x => ih (ρ.top x)

theorem Front.renameR_eval (p : Front) (u : ℕ → ℕ) (ρ : Env M) :
    (p.renameR u).eval ρ ↔ p.eval (ρ.pullR u) := by
  induction p generalizing ρ with
  | leaf p => exact p.renameR_eval _ _
  | bind b p ih => exact qcongr b fun x => ih (ρ.top x)

@[simp] theorem Front.renameN_signs (p : Front) (u : ℕ → ℕ) :
    (p.renameN u).signs = p.signs := by
  induction p <;> simp [renameN,signs, *]

@[simp] theorem Front.renameR_signs (p : Front) (u : ℕ → ℕ) :
    (p.renameR u).signs = p.signs := by
  induction p <;> simp [renameR,signs, *]

namespace Local

structure Ctx (M : Model) (X : Type) where
  num : Set (X → M.N)
  real : Set (X → M.R)
  fam : Set (X → M.F)

variable {Γ : Ctx M X} {Δ : Ctx M Y} {Θ : Ctx M Z}
  {π : Y → X} {η : Z → Y} {v : X → Env M}

structure Map (Δ : Ctx M Y) (Γ : Ctx M X) (π : Y → X) : Prop where
  num : ∀ {n}, Term Γ.num n → Term Δ.num (n ∘ π)
  real : ∀ {r}, Term Γ.real r → Term Δ.real (r ∘ π)
  fam : ∀ {f}, Term Γ.fam f → Term Δ.fam (f ∘ π)

theorem Map.refl (Γ : Ctx M X) : Map Γ Γ id := ⟨fun h => h,fun h => h,fun h => h⟩
theorem Map.trans (a : Map Δ Γ π) (b : Map Θ Δ η) : Map Θ Γ (π ∘ η) :=
  ⟨fun h => b.num (a.num h),fun h => b.real (a.real h),fun h => b.fam (a.fam h)⟩

def Ctx.upN (Γ : Ctx M X) : Ctx M (X × M.N) :=
  ⟨along Γ.num id,SetTree.lift Γ.real,SetTree.lift Γ.fam⟩
def Ctx.upR (Γ : Ctx M X) : Ctx M (X × M.R) :=
  ⟨SetTree.lift Γ.num,along Γ.real id,SetTree.lift Γ.fam⟩
def Ctx.upF (Γ : Ctx M X) : Ctx M (X × M.F) :=
  ⟨SetTree.lift Γ.num,SetTree.lift Γ.real,along Γ.fam id⟩

theorem Map.upN (Γ : Ctx M X) : Map Γ.upN Γ Prod.fst :=
  ⟨fun h => h.along id,fun h => h.lift,fun h => h.lift⟩
theorem Map.upR (Γ : Ctx M X) : Map Γ.upR Γ Prod.fst :=
  ⟨fun h => h.lift,fun h => h.along id,fun h => h.lift⟩
theorem Map.upF (Γ : Ctx M X) : Map Γ.upF Γ Prod.fst :=
  ⟨fun h => h.lift,fun h => h.lift,fun h => h.along id⟩

def numCtx (M : Model) : Ctx M M.N := ⟨{id},∅,∅⟩
def realCtx (M : Model) : Ctx M M.R := ⟨∅,{id},∅⟩
def null (M : Model) (X : Type) : Ctx M X := ⟨∅,∅,∅⟩

theorem numId (M : Model) : Term (numCtx M).num id := .inl rfl
theorem realId (M : Model) : Term (realCtx M).real id := .inl rfl

structure Allowed (Γ : Ctx M X) (v : X → Env M) : Prop where
  num : ∀ i, Term Γ.num (fun x => (v x).n i)
  real : ∀ i, Term Γ.real (fun x => (v x).r i)
  fam : ∀ i, Term Γ.fam (fun x => (v x).f i)

theorem Allowed.comp (a : Allowed Γ v) (m : Map Δ Γ π) : Allowed Δ (v ∘ π) :=
  ⟨fun _ => m.num (a.num _),fun _ => m.real (a.real _),fun _ => m.fam (a.fam _)⟩

theorem Allowed.shift (a : Allowed Γ v) :
    Allowed Γ.upF (fun w => (v w.1).top w.2) := by
  refine ⟨fun i => (Map.upF Γ).num (a.num i),fun i => (Map.upF Γ).real (a.real i),?_⟩
  rintro (_|i)
  · exact .inl (.inl rfl)
  exact (Map.upF Γ).fam (a.fam i)

theorem bound_term {B : Type} {G : Set (X → B)} {f : ℕ → X × B → B}
    (h : ∀ i, Term (along G id) (f i)) (b : B) :
    ∃ (d : ℕ → ℕ) (n : X → ℕ → B), (∀ i, Term G (fun x => n x i)) ∧
      ∀ x y, cons (n x) y ∘ d = fun i => f i (x,y) := by
  obtain ⟨d,n,q,t⟩ := SetTree.Term.bind h b
  let target := fun x i => n (i+1) x
  refine ⟨d,target,fun i => q _,fun x y => funext fun i => ?_⟩
  rw [comp_apply,t]
  cases d i with
  | zero => simp [cons]
  | succ k => simp [cons,target]

theorem bindF {v : X × M.F → Env M} (a : Allowed Γ.upF v) :
    ∃ (d : ℕ → ℕ) (u : X → Env M), Allowed Γ u ∧
      ∀ x y, ((u x).top y).pull d = v (x,y) := by
  obtain ⟨z⟩ := M.fam
  obtain ⟨d,t,r,e⟩ := bound_term (G:=Γ.fam) (f:=fun i w => (v w).f i) a.fam z
  let u : X → Env M := fun x => ⟨(v (x,z)).n,(v (x,z)).r,t x⟩
  refine ⟨d,u,⟨fun i => ((a.num i).pull z).1,fun i => ((a.real i).pull z).1,r⟩,?_⟩
  intro x y
  have m : (v (x,z)).n = (v (x,y)).n := funext fun i => (((a.num i).pull z).2 x y).symm
  have n : (v (x,z)).r = (v (x,y)).r := funext fun i => (((a.real i).pull z).2 x y).symm
  simp [u,Env.top,Env.pull,m,n,e]

theorem bindN {v : X × M.N → Env M} (a : Allowed Γ.upN v) :
    ∃ (d : ℕ → ℕ) (u : X → Env M), Allowed Γ u ∧
      ∀ x (y : M.N), ((u x).bind .num y).pullN d = v (x,y) := by
  obtain ⟨z⟩ := M.num
  obtain ⟨d,t,r,e⟩ := bound_term (G:=Γ.num) (f:=fun i w => (v w).n i) a.num z
  let u : X → Env M := fun x => ⟨t x,(v (x,z)).r,(v (x,z)).f⟩
  refine ⟨d,u,⟨r,fun i => ((a.real i).pull z).1,fun i => ((a.fam i).pull z).1⟩,?_⟩
  intro x y
  have m : (v (x,z)).r = (v (x,y)).r := funext fun i => (((a.real i).pull z).2 x y).symm
  have n : (v (x,z)).f = (v (x,y)).f := funext fun i => (((a.fam i).pull z).2 x y).symm
  simp [u,Env.bind,Env.pullN,m,n,e]

theorem bindR {v : X × M.R → Env M} (a : Allowed Γ.upR v) :
    ∃ (d : ℕ → ℕ) (u : X → Env M), Allowed Γ u ∧
      ∀ x (y : M.R), ((u x).bind .real y).pullR d = v (x,y) := by
  obtain ⟨z⟩ := M.real
  obtain ⟨d,t,r,e⟩ := bound_term (G:=Γ.real) (f:=fun i w => (v w).r i) a.real z
  let u : X → Env M := fun x => ⟨(v (x,z)).n,t x,(v (x,z)).f⟩
  refine ⟨d,u,⟨fun i => ((a.num i).pull z).1,r,fun i => ((a.fam i).pull z).1⟩,?_⟩
  intro x y
  have m : (v (x,z)).n = (v (x,y)).n := funext fun i => (((a.num i).pull z).2 x y).symm
  have n : (v (x,z)).f = (v (x,y)).f := funext fun i => (((a.fam i).pull z).2 x y).symm
  simp [u,Env.bind,Env.pullR,m,n,e]

end Local
end GapStudy.ThreeSort
