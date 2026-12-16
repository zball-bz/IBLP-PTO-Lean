import KPLevels.Read

/-! A ternary generator. Flag 0 copies an argument, flag 1
adjoins a member, and flag i+2 decodes a definition over the
i-th row. Every flag is itself representable by ordinal letters. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def Adjoins (V : Relation U) (x y z : U) := ∀ u, Mem V u z ↔ Mem V u x ∨ u=y

theorem check_Adjoins [Nonempty U] (a0 : Term Γ f0) (a1 : Term Γ f1) (a2 : Term Γ f2) :
    Def V Γ (fun z => Adjoins V (f0 z) (f1 z) (f2 z)) := by
  have d : Def V Γ (fun z => Mem V (f1 z) (f2 z) ∧ Sub V (f0 z) (f2 z) ∧
      ∀ u, Mem V u (f2 z) → Mem V u (f0 z) ∨ u=f1 z) := by kp_form
  refine d.congr ?_
  intro z
  exact ⟨fun ⟨q,s,p⟩ u => ⟨p u,by rintro (j|rfl);exact s _ j;exact q⟩,
    fun t => ⟨(t _).mpr (.inr rfl),fun _ v => (t _).mpr (.inl v),fun u => (t u).mp⟩⟩

def Call (V : Relation U) (c g r x y z : U) :=
  (Zero V r ∧ z=x) ∨
  ∃ j, Mem V j r ∧ Check.Succ V j r ∧ ((Zero V j ∧ Adjoins V x y z) ∨
    ∃ i, Mem V i j ∧ Check.Succ V i j ∧ Extract V c g i x y z)

theorem check_Call [Nonempty U] (a0 : Term Γ f0) (a1 : Term Γ f1) (a2 : Term Γ f2)
    (a3 : Term Γ f3) (a4 : Term Γ f4) (a5 : Term Γ f5) :
    Def V Γ (fun z => Call V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z) (f5 z)) := by
  unfold Call
  kp_form

structure Resource (V : Relation U) (c g : U) where
  H : Core V
  safe : SafeHull V c
  omega : Mem V H.omega c
  graph : Mem V g c
  valid : ∃ η a, Levels.History.Runs V η g a

namespace Resource
variable (R : Resource V c g)
include R

theorem unique (p : Extract V c g i f u x) (q : Extract V c g i f u y)
    (m : Mem V x c) (n : Mem V y c) : x=y := by
  obtain ⟨η,a,r⟩ := R.valid
  obtain ⟨b,_,d,_,t,_,l,e⟩ := p
  obtain ⟨b',_,d',_,t',_,l',e'⟩ := q
  obtain ⟨rfl,rfl,rfl⟩ := (r.2.2.2.1 _ _ _ _ l).2.1 _ _ _ l'
  apply R.H.ext
  intro z
  by_cases u : Mem V z c
  · exact (e _ u).trans (e' _ u).symm
  exact iff_of_false (fun h => u (R.safe.1 _ m _ h)) (fun h => u (R.safe.1 _ n _ h))

theorem single (p : Call V c g r x y z) (q : Call V c g r x y u)
    (m : Mem V z c) (n : Mem V u c) : z=u := by
  rcases p with ⟨h,e⟩|⟨j,l,f,d⟩
  · rcases q with ⟨_,s⟩|⟨k,b,_⟩
    · exact e.trans s.symm
    exact (h _ b).elim
  rcases q with ⟨h,_⟩|⟨j',_,t,b⟩
  · exact (h _ l).elim
  obtain rfl := R.H.kp.same_pred f t
  rcases d with ⟨h,e⟩|⟨i,a,o,e⟩
  · rcases b with ⟨_,v⟩|⟨k,w,_⟩
    · exact R.H.ext _ _ fun w => (e w).trans (v w).symm
    exact (h _ w).elim
  rcases b with ⟨h,_⟩|⟨i',_,w,v⟩
  · exact (h _ a).elim
  obtain rfl := R.H.kp.same_pred o w
  exact R.unique e v m n

theorem decode (b0 : Levels.Row V g i b d t) (p0 : Mem V p c) (x0 : Mem V x c)
    (q : Levels.Defines V (Truth.tests V) b d t f p x) :
    Extract V c g i f p x := by
  obtain ⟨_,v,w,k⟩ := row_coords R.safe.1 R.graph b0
  exact ⟨b,v,d,w,t,k,b0,(defines_here R.H R.safe.1 R.omega v w p0 x0).mpr q⟩

#print axioms single
end Resource
end
end GapStudy.Separation
