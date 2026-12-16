import ZThree.Recursion

/-!
A real has a unique representative inside the pointed-set universe
of SetTree. This representative and the relation reading its least
ordinal description use just low formulas.
-/
namespace GapStudy.ThreeSort.Local.Ground
open OmegaY.PTO.Gap OmegaY.PTO.Gap.SetTree
open SetTree.Build
open Function Arithmetic
variable {M : Model} {X : Type} (B : Ground M)
  {Γ : SetTree.Ctx (Reals M) X} {f g : X → Obj B.ar} {a b : Obj B.ar}

noncomputable def asSet (x : M.R) : Obj B.ar :=
  (SetTree.real B.ar (show Reals M (setOfReal M x) from ⟨x,rfl⟩)).choose

theorem real_sub (x : M.R) : ∀ z, mem z (B.asSet x) → mem z (omega B.ar) :=
  (SetTree.real B.ar (show Reals M (setOfReal M x) from ⟨x,rfl⟩)).choose_spec.1

theorem read_mem (x : M.R) (i : M.N) :
    mem (num B.ar i) (B.asSet x) ↔ M.lower i x :=
  (SetTree.real B.ar (show Reals M (setOfReal M x) from ⟨x,rfl⟩)).choose_spec.2 i

theorem real_eq (x : M.R) (z : Obj B.ar) :
    B.asSet x = z ↔
      (∀ y, mem y z → mem y (omega B.ar)) ∧ (∀ i, mem (num B.ar i) z ↔ M.lower i x) := by
  constructor
  · rintro rfl
    exact ⟨B.real_sub x,B.read_mem x⟩
  rintro ⟨u,v⟩
  apply SetTree.ext
  intro y
  constructor
  · intro m
    obtain ⟨i,rfl⟩ := (numbers _ _).mp (B.real_sub x _ m)
    exact (v i).mpr ((B.read_mem _ _).mp m)
  intro m
  obtain ⟨i,rfl⟩ := (numbers _ _).mp (u _ m)
  exact (B.read_mem _ _).mpr ((v i).mp m)

theorem injective_real : Injective B.asSet := by
  intro x y e
  exact M.real_ext fun i => by rw [← B.read_mem x,← B.read_mem y,e]

theorem asSet_expr {u : X → M.R} (p : Term Γ.real (oldReal M ∘ u)) :
    Expr Γ (fun x => B.asSet (u x)) := by
  constructor
  intro Y Δ π m z t
  have h : SetTree.Def B.ar Δ (fun y =>
      (∀ v, mem v (elem (z y)) → mem v (omega B.ar)) ∧
      (∀ i, mem (num B.ar i) (elem (z y)) ↔ M.lower i (u (π y)))) := by
    refine SetTree.Def.and ?_ ?_
    · refine allObj ?_
      intro K Θ ρ n v a
      exact (a.expr.mem (t.expr.comp n)).imp (a.expr.mem (Expr.const _ _))
    refine SetTree.allN ?_
    intro K Θ ρ n i r
    exact ((Expr.num B.ar r).mem (t.expr.comp n)).iff (SetTree.Def.mem B.ar r ((m.trans n).real p))
  exact h.congr fun y => (B.real_eq _ _).symm

def C (z : M.R) := L (B.asSet z)

def Letter (i : Obj B.ar) (z : M.R) :=
  Letters.Read i (B.asSet z) ∧ ∀ j, mem j i → ¬Letters.Read j (B.asSet z)

theorem letter_def {u : X → M.R} {i : X → Obj B.ar} (p : Expr Γ i)
    (q : Term Γ.real (oldReal M ∘ u)) :
    SetTree.Def B.ar Γ (fun x => B.Letter (i x) (u x)) := by
  have a := B.asSet_expr q
  refine (Letters.read_def p a).and (allObj ?_)
  intro Y Δ π m j t
  exact (t.expr.mem (p.comp m)).imp (Letters.read_def t.expr (a.comp m)).neg

theorem letter_exists {z : M.R} (c : B.C z) : ∃ i, B.Letter i z := by
  obtain ⟨_,_,rfl,i,h,l⟩ := Letters.select (P:=fun x => x = B.asSet z)
    (fun t => t.eq (Expr.const _ _)) ⟨_,c,rfl⟩
  exact ⟨_,h,fun _ m a => l _ m _ a c rfl⟩

theorem letter_single {z : M.R} (p : B.Letter a z) (q : B.Letter b z) : a=b := by
  rcases Build.compare _ _ p.1.ord q.1.ord with l|l|l
  · exact (q.2 _ l p.1).elim
  · exact l
  exact (p.2 _ l q.1).elim

theorem value_single {x y : M.R} (p : B.Letter a x) (q : B.Letter a y) : x=y :=
  B.injective_real (p.1.single q.1)

theorem c_def : Unary (M:=M) B.C := by
  intro X Γ z h
  apply Simple.of_old (A:=B.ar)
  have a : Term Γ.old.real (oldReal M ∘ z) := by
    rcases h with h|⟨t,h⟩
    · exact .inl ⟨⟨z,h⟩,rfl⟩
    exact .inr ⟨oldReal M t,fun x => congrArg _ (h x)⟩
  exact class_def (B.asSet_expr a)

#print axioms asSet_expr
#print axioms letter_exists
#print axioms c_def
end GapStudy.ThreeSort.Local.Ground
