import KPLevels.Low

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
namespace Scene
variable (B : Scene V) [Nonempty U]

omit [Nonempty U] in
theorem initial_terms (r : ℕ → U) (j) :
    Term {id} (fun x => ThreeSort.cons r x j) := by
  cases j with
  | zero => exact ident
  | succ i => exact .const _

theorem low : LowCA B.model := by
  intro k p ρ
  cases k with
  | num =>
    have h : Def V {id} (fun x => B.eval (ThreeSort.cons (B.nums ρ) x)
        (B.realsOf ρ) (B.families ρ) p) :=
      B.eval_def p (initial_terms (B.nums ρ)) (fun _ => .const _)
        (fun _ => constant_response V _ _)
    obtain ⟨a,m⟩ := B.kp.separate B.H.omega h
    have s : Sub V a B.H.omega := fun _ k => ((m _).mp k).1
    refine ⟨⟨a,(B.reals _).mpr s⟩,fun x => ?_⟩
    have e : B.nums (ρ.bind .num x)=ThreeSort.cons (B.nums ρ) x.val := by
      funext i;cases i <;> rfl
    have h := B.eval_iff p (ρ.bind .num x)
    rw [e] at h
    exact (m _).trans ((and_iff_right ((B.H.numbers _).mp x.property)).trans h)
  | real =>
    have h : Def V {id} (fun x => B.eval (B.nums ρ)
        (ThreeSort.cons (B.realsOf ρ) x) (B.families ρ) p) :=
      B.eval_def p (fun _ => .const _) (initial_terms (B.realsOf ρ))
        (fun _ => constant_response V _ _)
    obtain ⟨a,m⟩ := B.kp.separate B.D h
    have s : Sub V a B.D := fun _ k => ((m _).mp k).1
    refine ⟨⟨a,s⟩,fun x => ?_⟩
    have e : B.realsOf (ρ.bind .real x)=ThreeSort.cons (B.realsOf ρ) x.val := by
      funext i;cases i <;> rfl
    have h := B.eval_iff p (ρ.bind .real x)
    rw [e] at h
    exact (m _).trans ((and_iff_right x.property).trans h)

noncomputable def ground : Local.Ground B.model :=
  Classical.choice (Local.ground B.numeric (zero_iff.mpr B.low))

def realPair (x y z : U) :=
  let n := histEnv B.ground.zero.val B.ground.one.val B.ground.zero.val
  B.eval n (histEnv x y z) (fun _ k => Mem V k B.D) (GapNext.Strong.Syntax.pair 0 1 2)

theorem realPair_def (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => B.realPair (f0 z) (f1 z) (f2 z)) := by
  apply B.eval_def (r:=fun j z => histEnv (f0 z) (f1 z) (f2 z) j)
    (p:=fun _ _ x => Mem V x B.D)
    (n:=fun j _ => histEnv B.ground.zero.val B.ground.one.val B.ground.zero.val j)
  · exact fun _ => .const _
  · intro j
    by_cases e : j=0
    · subst j;exact u
    by_cases f : j=1
    · subst j;exact v
    simp only [histEnv,e,f,if_false];exact w
  exact fun _ => constant_response V _ _

theorem realPair_iff (x y z : B.model.R) :
    B.realPair x.val y.val z.val ↔ B.ground.pair x y=z := by
  let A := B.ground
  let ρ : ThreeSort.Env B.model := ⟨histEnv A.zero A.one A.zero,histEnv x y z,
    fun _ => ⟨B.D,fun _ k => k⟩⟩
  have e : B.nums ρ=histEnv A.zero.val A.one.val A.zero.val := by
    funext i;dsimp only [nums,ρ,histEnv];split_ifs <;> rfl
  have f : B.realsOf ρ=histEnv x.val y.val z.val := by
    funext i;dsimp only [realsOf,ρ,histEnv];split_ifs <;> rfl
  have t := B.eval_iff (GapNext.Strong.Syntax.pair 0 1 2) ρ
  rw [e,f] at t
  exact t.trans (GapNext.Strong.Syntax.pair_eval A 0 1 2 ρ rfl rfl)

#print axioms low
#print axioms realPair_iff
end Scene

theorem check_realPair [Nonempty U] (B : Scene V) (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => B.realPair (f0 z) (f1 z) (f2 z)) := B.realPair_def u v w

end
end GapStudy.Separation
