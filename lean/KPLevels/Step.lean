import KPLevels.Parameters

/-! Consequences of an actual successor row. These use only a
fixed number of variables, with parameters in the previous row. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse Formula

theorem inner_trans (o : Head.Trans V c) (x : Inside V c) :
    Head.Trans (inner V c) x ↔ Head.Trans V x.val := by
  constructor
  · intro h y m z l
    exact h ⟨y,o _ x.property _ m⟩ m ⟨z,o _ (o _ x.property _ m) _ l⟩ l
  exact fun h y m z l => h y.val m z.val l

theorem inner_ord (o : Head.Trans V c) (x : Inside V c) :
    Head.Ord (inner V c) x ↔ Head.Ord V x.val := by
  apply and_congr (inner_trans o x)
  constructor
  · intro h y m
    let u : Inside V c := ⟨y,o _ x.property _ m⟩
    exact (inner_trans o u).mp (h u m)
  exact fun h y m => (inner_trans o y).mpr (h _ m)

def StepInto (V : Relation U) (a b : U) :=
  ∃d t, Truth.RowTest V a d t ∧ Levels.Def V (Truth.tests V) b a d t

namespace StepInto
variable (s0 : StepInto V a b) (H : Core V)
include s0 H

theorem define {q : Formula} (m : Matrix false q) (τ : ℕ → Option (Inside V a)) :
    ∃g, Mem V g b ∧ ∀ z, Mem V z g ↔ ∃x : Inside V a, x.val=z ∧
      EdgeCode.Sat (inner V a) q (fun i => (τ i).getD x) := by
  obtain ⟨_,_,r,s⟩ := s0
  exact H.define r s m τ

theorem sub (o : Head.Trans V a) : Sub V a b := by
  intro x m
  let τ : ℕ → Option (Inside V a) := fun i => if i=1 then some ⟨x,m⟩ else none
  obtain ⟨g,t,e⟩ := s0.define H (.mem 0 1) τ
  have k : g=x := by
    apply H.ext
    intro y
    refine (e y).trans ?_
    constructor
    · rintro ⟨w,rfl,q⟩
      exact q
    exact fun l => ⟨⟨y,o _ m _ l⟩,rfl,l⟩
  exact k ▸ t

theorem level : Mem V a b := by
  obtain ⟨g,t,e⟩ := s0.define H (.eq 0 0) (fun _ => none)
  have k : g=a := by
    apply H.ext
    intro y
    refine (e y).trans ?_
    exact ⟨by rintro ⟨w,rfl,_⟩;exact w.property,fun l => ⟨⟨y,l⟩,rfl,rfl⟩⟩
  exact k ▸ t

theorem trans (o : Head.Trans V a) : Head.Trans V b := by
  have s := s0.sub H o
  obtain ⟨_,_,_,h⟩ := s0
  intro x m y n
  obtain ⟨_,_,_,v⟩ := h.1 _ m
  exact s _ ((v _).mp n).1

theorem ordinal (o : Head.Trans V a) (k : Head.Ord V i) (l : Sub V i a)
    (h : ∀x, Mem V x a → Head.Ord V x → Mem V x i) : Mem V i b := by
  have m : Matrix false (Index.ordinal 0) := by
    have t (i) : Matrix false (Index.transitive i) := Val.all_matrix _
      (Val.imp_matrix (.mem _ _) (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (.mem _ _))))
    exact .both (t _) (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (t _)))
  obtain ⟨g,t,e⟩ := s0.define H m (fun _ => none)
  have r : g=i := by
    apply H.ext
    intro y
    refine (e y).trans ?_
    constructor
    · rintro ⟨x,rfl,f⟩
      exact h _ x.property ((inner_ord o x).mp ((Index.ordinal_real _).mp f))
    intro v
    let x : Inside V a := ⟨y,l _ v⟩
    exact ⟨x,rfl,(Index.ordinal_real _).mpr ((inner_ord o x).mpr (PairLex.member_ord k v))⟩
  exact r ▸ t

theorem step (o : Head.Trans V a) : Levels.History.Step V a b := by
  refine ⟨o,?_,?_⟩
  · intro i q m
    let τ := update (fun _ : ℕ => none) 8 (some i)
    obtain ⟨g,t,e⟩ := s0.define H m τ
    refine ⟨g,t,fun z => (e _).trans (exists_congr fun x => and_congr Iff.rfl ?_)⟩
    apply Iff.of_eq;apply congrArg (EdgeCode.Sat _ _);funext j
    by_cases h : j=8 <;> simp [τ,Truth.singletonEnv,h]
  intro i j q m
  let τ := update (update (fun _ : ℕ => none) 8 (some i)) 9 (some j)
  obtain ⟨g,t,e⟩ := s0.define H m τ
  refine ⟨g,t,fun z => (e _).trans (exists_congr fun x => and_congr Iff.rfl ?_)⟩
  apply Iff.of_eq;apply congrArg (EdgeCode.Sat _ _);funext k
  by_cases h : k=9
  · subst k;simp [τ,Truth.twoEnv]
  by_cases f : k=8 <;> simp [τ,Truth.twoEnv,Truth.singletonEnv,h,f]

#print axioms ordinal
#print axioms step
end StepInto
end
end GapStudy.Separation
