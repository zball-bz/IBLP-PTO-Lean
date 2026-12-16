import KPLevels.Stages

/-! A bounded partial evaluator for definitions over rows of a given
history. Only a single history and an auxiliary transitive domain
are used. The history does not have to assign ordinal codes to the
objects it describes. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse

theorem coords (tr : Head.Trans V c) (e : Mem V z c) (p : Graph.Pair V z x y) :
    Mem V x c ∧ Mem V y c := by
  have sub {v} (h : v=x ∨ v=y) : Mem V v c := by
    obtain ⟨u,m,t⟩ := p.coords.mpr h
    exact tr _ (tr _ e _ m) _ t
  exact ⟨sub (.inl rfl),sub (.inr rfl)⟩

theorem row_coords (tr : Head.Trans V c) (e : Mem V g c) (p : Levels.Row V g i b d t) :
    Mem V i c ∧ Mem V b c ∧ Mem V d c ∧ Mem V t c := by
  obtain ⟨z,m,u,v,p,q,r⟩ := p
  obtain ⟨i0,u0⟩ := coords tr (tr _ e _ m) p
  obtain ⟨b0,v0⟩ := coords tr u0 q
  exact ⟨i0,b0,coords tr v0 r⟩

theorem check_RowFact [Nonempty U] (a0 : Term Γ f0) (a1 : Term Γ f1) (a2 : Term Γ f2)
    (a3 : Term Γ f3) (a4 : Term Γ f4) :
    Def V Γ (fun z => Levels.Row V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z)) := by
  have q : Def V Γ (fun z => ∃ u, Mem V u (f0 z) ∧ ∃ a, Mem V a u ∧
      ∃ v, Mem V v a ∧ Graph.Pair V u (f1 z) v ∧ ∃ b, Mem V b v ∧
      ∃ w, Mem V w b ∧ Graph.Pair V v (f2 z) w ∧ Graph.Pair V w (f3 z) (f4 z)) := by kp_form
  refine q.congr ?_
  intro z
  constructor
  · rintro ⟨u,l,_,_,v,_,p,_,_,w,_,r,s⟩
    exact ⟨u,l,v,w,p,r,s⟩
  rintro ⟨u,l,v,w,p,r,s⟩
  obtain ⟨a,j,k⟩ := p.coords.mpr (.inr rfl)
  obtain ⟨b,g,h⟩ := r.coords.mpr (.inr rfl)
  exact ⟨u,l,a,j,v,k,p,b,g,w,h,r,s⟩

def TestAppend (V : Relation U) (c p y q : U) :=
  EdgeCode.Sat V (HeadTest.form (Val.append 0 1 2)) (inputs c p y q)

theorem check_TestAppend (p0 : Term Γ f0) (i0 : Term Γ f1) (g0 : Term Γ f2) (x0 : Term Γ f3) :
    Def V Γ (fun z => TestAppend V (f0 z) (f1 z) (f2 z) (f3 z)) := by
  refine ⟨_,HeadTest.small (Val.append 0 1 2),
    fun j z => inputs (f0 z) (f1 z) (f2 z) (f3 z) j,?_,fun _ => Iff.rfl⟩
  intro j
  by_cases a : j=0
  · subst j;exact i0
  by_cases b : j=8
  · subst j;exact g0
  by_cases c : j=13
  · subst j;exact p0
  simp only [inputs,a,b,c,if_false];exact x0

theorem test_append (H : Core V) (tr : Head.Trans V c) (w : Mem V H.omega c)
    (p0 : Mem V p c) (y0 : Mem V y c) (q0 : Mem V q c) :
    TestAppend V c p y q ↔ Val.Append V p y q := by
  let σ : ℕ → Inside V c := fun j => if j=0 then ⟨p,p0⟩ else if j=1 then ⟨y,y0⟩ else ⟨q,q0⟩
  have fits (j : ℕ) : inputs c p y q (HeadTest.slot j)=(σ j).val := by
    by_cases a : j=0
    · subst j;rfl
    by_cases b : j=1
    · subst j;rfl
    simp (disch:=omega) [inputs,HeadTest.slot,σ,a,b]
  exact (Levels.History.form_inner (σ:=σ) (τ:=inputs c p y q) (Val.append_matrix 0 1 2)
    rfl fits).trans ((Val.append_real (σ:=σ) 0 1 2).trans
      ((H.passage tr w).kp_append H (σ 2) (σ 0) (σ 1)))

def DefinesHere (V : Relation U) (c b d t f p x : U) :=
  ∀ y, Mem V y c → (Mem V y x ↔ Mem V y b ∧ ∃ q, Mem V q d ∧
    TestAppend V c p y q ∧ Graph.Entry V t f q)

theorem check_DefinesHere [Nonempty U] (a0 : Term Γ f0) (a1 : Term Γ f1)
    (a2 : Term Γ f2) (a3 : Term Γ f3) (a4 : Term Γ f4) (a5 : Term Γ f5) (a6 : Term Γ f6) :
    Def V Γ (fun z => DefinesHere V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z) (f5 z) (f6 z)) := by
  unfold DefinesHere
  kp_form

theorem defines_here (H : Core V) (tr : Head.Trans V c) (w : Mem V H.omega c)
    (b0 : Mem V b c) (d0 : Mem V d c) (p0 : Mem V p c) (x0 : Mem V x c) :
    DefinesHere V c b d t f p x ↔ Levels.Defines V (Truth.tests V) b d t f p x := by
  have e (y) (m : Mem V y c) : (∃ q, Mem V q d ∧ TestAppend V c p y q ∧ Graph.Entry V t f q) ↔
      ∃ q, Mem V q d ∧ Val.Append V p y q ∧ Graph.Entry V t f q := by
    exact ⟨fun ⟨q,r,v,l⟩ => ⟨q,r,(test_append H tr w p0 m (tr _ d0 _ r)).mp v,l⟩,
      fun ⟨q,r,v,l⟩ => ⟨q,r,(test_append H tr w p0 m (tr _ d0 _ r)).mpr v,l⟩⟩
  constructor
  · intro h y
    by_cases m : Mem V y c
    · exact (h y m).trans (and_congr Iff.rfl (e _ m))
    exact iff_of_false (fun j => m (tr _ x0 _ j)) (fun j => m (tr _ b0 _ j.1))
  exact fun g y m => (g y).trans (and_congr Iff.rfl (e _ m).symm)

def Extract (V : Relation U) (c g i f p x : U) :=
  ∃ b, Mem V b c ∧ ∃ d, Mem V d c ∧ ∃ t, Mem V t c ∧ Levels.Row V g i b d t ∧
    DefinesHere V c b d t f p x

theorem check_Extract [Nonempty U] (a0 : Term Γ f0) (a1 : Term Γ f1)
    (a2 : Term Γ f2) (a3 : Term Γ f3) (a4 : Term Γ f4) (a5 : Term Γ f5) :
    Def V Γ (fun z => Extract V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z) (f5 z)) := by
  unfold Extract
  kp_form
  apply check_RowFact <;> kp_form

#print axioms defines_here
#print axioms check_Extract
end
end GapStudy.Separation
