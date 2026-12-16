import KPLevels.Transport

/-! A linear order on a set of reals either has a set descent,
or has an ordinal as order type. This includes the empty order.
The hypotheses are exactly the stated internal set assumptions. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

theorem Ranking.transport (k : Ranking V a w) (M : KP V) [Nonempty U]
    (p : Injection V d a f) : Ranking V d w := by
  intro x r u h
  obtain ⟨b,q,v,s⟩ := (p.restrict u).reduce M r
  rcases k b q v (s.linear h) with ⟨_,e⟩|⟨t,_,e⟩
  · exact .inl (s.pull_fall M h e)
  exact .inr ⟨t,s.pull_rank M h e⟩

theorem Fall.no_least (h : Fall V w d r f) (M : KP V) [Nonempty U]
    (l : Head.Omega V w) : ¬ HasLeast V d r := by
  intro p
  obtain ⟨b,k⟩ := M.separate d (P:=fun x => ∃i, Mem V i w ∧ Graph.Entry V f i x) (by kp_form)
  obtain ⟨i,m,_⟩ := l.1.1
  obtain ⟨x,t,_⟩ := h.1.2 _ m
  have v := h.2.1 _ _ t
  obtain ⟨y,_,n,s⟩ := p b ⟨x,v,(k _).mpr ⟨v,i,m,t⟩⟩
  obtain ⟨_,j,u,e⟩ := (k _).mp n
  obtain ⟨a,l,q⟩ := l.1.2 _ u
  obtain ⟨z,g,_⟩ := h.1.2 _ l
  have d := h.2.1 _ _ g
  exact s _ d ((k _).mpr ⟨d,_,l,g⟩) (h.2.2 _ _ _ _ q e g)

theorem Rank.least (k : Rank V d r t f) (M : KP V) [Nonempty U] : HasLeast V d r := by
  rintro c ⟨x,u,v⟩
  obtain ⟨b,h⟩ := M.separate t (P:=fun i => ∃y, Mem V y d ∧ Mem V y c ∧ Graph.Entry V f y i)
    (by kp_form)
  obtain ⟨i,e,_⟩ := k.2.1.1.2 _ u
  have m := (h i).mpr ⟨(k.2.1.2 i).mpr ⟨x,e⟩,x,u,v,e⟩
  obtain ⟨j,n,l⟩ := M.facts.regular b ⟨i,m⟩
  obtain ⟨_,y,y0,y1,q⟩ := (h _).mp n
  refine ⟨y,y0,y1,?_⟩
  intro z w p s
  obtain ⟨a,t,_⟩ := k.2.1.1.2 _ w
  exact l a ((k.2.2 _ _ _ _ t q).2.mp s) ((h _).mpr ⟨(k.2.1.2 a).mpr ⟨z,t⟩,z,w,p,t⟩)

theorem Ranking.iff_least (k : Ranking V a w) (M : KP V) [Nonempty U]
    (l : Head.Omega V w) (u : Sub V d a) (h : Linear V d r) :
    (∃b f, Rank V d r b f) ↔ HasLeast V d r := by
  constructor
  · rintro ⟨_,_,p⟩
    exact p.least M
  exact fun q => (k _ _ u h).resolve_left (fun ⟨_,p⟩ => p.no_least M l q)

theorem Ranking.iff_no_fall (k : Ranking V a w) (M : KP V) [Nonempty U]
    (l : Head.Omega V w) (u : Sub V d a) (h : Linear V d r) :
    (∃b f, Rank V d r b f) ↔ ¬∃g, Fall V w d r g :=
  ⟨fun e ⟨_,p⟩ => p.no_least M l ((k.iff_least M l u h).mp e),
    fun e => (k _ _ u h).resolve_left e⟩

namespace KP
variable (M : KP V) [Nonempty U]
include M

theorem rank_reals (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (q : FirstUncountable V a w) (s : Delta2 V w) :
    ∃d f, AllReals V w d ∧ Injection V d a f ∧ Ranking V d w := by
  obtain ⟨d,f,p,h⟩ := M.reals l n q
  exact ⟨d,f,p,h,(M.second_of_constructible l n q s).transport M h⟩

theorem real_order (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (q : FirstUncountable V a w) (s : Delta2 V w)
    (u : ∀x, Mem V x d → Sub V x w) (h : Linear V d r) :
    ((∃ b f, Rank V d r b f) ↔ HasLeast V d r) ∧
    ((∃ b f, Rank V d r b f) ↔ ¬∃g, Fall V w d r g) := by
  obtain ⟨z,_,e,_,p⟩ := M.rank_reals l n q s
  have k : Sub V d z := fun _ m => (e _).mpr (u _ m)
  exact ⟨p.iff_least M n k h,p.iff_no_fall M n k h⟩

#print axioms rank_reals
#print axioms real_order
end KP
end
end GapStudy.Separation
