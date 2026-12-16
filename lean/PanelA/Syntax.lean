import ZThree.ArithPrefix

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! A small, uniform language for the arithmetic component of a
route. The order and operations have the original meanings in every
world. No instance of well-foundedness is put on these numbers. -/
scoped instance numLt (A : World) : LT A.N := ⟨A.pred lessIndex⟩
scoped instance numLe (A : World) : LE A.N := ⟨fun x y => ¬A.pred lessIndex y x⟩
scoped instance numZero (A : World) : Zero A.N := ⟨A.raw.zero⟩
scoped instance numOne (A : World) : _root_.One A.N := ⟨A.raw.S A.raw.zero⟩
scoped instance numAdd (A : World) : Add A.N := ⟨addition A⟩
scoped instance numSub (A : World) : Sub A.N := ⟨subtract A⟩
scoped instance numMul (A : World) : Mul A.N := ⟨multiply A⟩

@[simp] theorem lt_std (x y : genuine.N) : @LT.lt _ (numLt genuine) x y ↔ (x : ℕ)<(y : ℕ) := by
  change OneY.PairPTO.ACA.standard lessIndex x y ↔ _
  rw [standard_less]
@[simp] theorem le_std (x y : genuine.N) : @LE.le _ (numLe genuine) x y ↔ (x : ℕ)≤(y : ℕ) := by
  change ¬OneY.PairPTO.ACA.standard lessIndex y x ↔ _
  rw [standard_less]
  exact not_lt
@[simp] theorem zero_std : (0 : genuine.N)=(0 : ℕ) := rfl
@[simp] theorem one_std : (1 : genuine.N)=(1 : ℕ) := rfl
@[simp] theorem succ_std (x : ℕ) : genuine.raw.S x=x+1 := rfl
@[simp] theorem left_std (x : ℕ) : genuine.raw.left x=x.unpair.1 := rfl
@[simp] theorem right_std (x : ℕ) : genuine.raw.right x=x.unpair.2 := rfl
@[simp] theorem pair_std (x y : ℕ) : genuine.raw.pair x y=Nat.pair x y := rfl
@[simp] theorem add_std (x y : genuine.N) : @HAdd.hAdd _ _ _ (@instHAdd _ (numAdd genuine)) x y=(x : ℕ)+(y : ℕ) := eval_lift₂ Primrec.nat_add.to_comp _ _
@[simp] theorem sub_std (x y : genuine.N) : @HSub.hSub _ _ _ (@instHSub _ (numSub genuine)) x y=(x : ℕ)-(y : ℕ) := eval_lift₂ Primrec.nat_sub.to_comp _ _
@[simp] theorem mul_std (x y : genuine.N) : @HMul.hMul _ _ _ (@instHMul _ (numMul genuine)) x y=(x : ℕ)*(y : ℕ) := eval_lift₂ Primrec.nat_mul.to_comp _ _

variable {Γ : Context} {x y : Value Γ}

theorem premise {x : Value (up Γ)} (q : ∀ A u, x A u=x A (u.1,A.raw.zero))
    (p : Term Γ (fun A u => x A (u,A.raw.zero))) : Term (up Γ) x :=
  (funext fun A => funext (q A) : x=(fun A u => x A (u.1,A.raw.zero))) ▸
    (p.comp (Carries.fst _))

theorem le_def (a : Term Γ x) (b : Term Γ y) :
    Def Γ (fun A u => x A u≤y A u) := (b.lt a).neg
theorem lt_def (a : Term Γ x) (b : Term Γ y) :
    Def Γ (fun A u => x A u<y A u) := a.lt b
theorem zero_def : Term Γ (fun A _ => (0:A.N)) := Term.zero
theorem one_def : Term Γ (fun A _ => (1:A.N)) := Term.one
theorem add_def (a : Term Γ x) (b : Term Γ y) :
    Term Γ (fun A u => x A u+y A u) := lift₂_def Primrec.nat_add.to_comp a b
theorem sub_def (a : Term Γ x) (b : Term Γ y) :
    Term Γ (fun A u => x A u-y A u) := lift₂_def Primrec.nat_sub.to_comp a b
theorem mul_def (a : Term Γ x) (b : Term Γ y) :
    Term Γ (fun A u => x A u*y A u) := lift₂_def Primrec.nat_mul.to_comp a b

macro "num_form" : tactic =>
  `(tactic| repeat' first
    | assumption
    | exact (Mark.snd _).term
    | apply Def.and
    | apply Def.or
    | apply Def.iff
    | apply Term.not_eq
    | apply lt_def
    | apply le_def
    | apply Def.neg
    | apply Def.imp
    | apply Def.all'
    | apply Def.exists'
    | apply Term.eq
    | apply Term.rel
    | apply Term.run
    | exact zero_def
    | exact one_def
    | apply Term.pair
    | apply Term.left
    | apply Term.right
    | apply Term.succ
    | apply add_def
    | apply sub_def
    | apply mul_def
    | apply Term.lift₂
    | apply Term.lift
    | exact Term.isNum
    | exact Term.zero
    | (apply premise;exact fun _ _ => rfl)
    | exact Def.top _
    | exact Def.bottom _)

theorem add_one (A : World) : ∀ x : A.N, x+1=A.raw.S x := by
  apply transfer (P:=fun A => ∀ x : A.N, x+1=A.raw.S x)
  · num_form
  intro x; rw [add_std];rfl

#print axioms add_one

end
end GapStudy.ThreeSort.Local.Arith.Moves
