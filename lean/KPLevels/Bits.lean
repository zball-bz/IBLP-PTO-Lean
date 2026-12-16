import KPLevels.Choice
import KPSep.Countable

/-! Bounded injection witnesses and their real codes. A diagonal
bit specifies membership in the range. Off the diagonal a bit
specifies membership of the decoded source elements. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def Fits (V : Relation U) (a w g : U) :=
  (∀ x, Mem V x a → ∃ i, Mem V i w ∧ Graph.Entry V g x i) ∧
  (∀ x, Mem V x a → ∀ i, Mem V i w → ∀ j, Mem V j w →
    Graph.Entry V g x i → Graph.Entry V g x j → i=j) ∧
  ∀ i, Mem V i w → ∀ x, Mem V x a → ∀ y, Mem V y a →
    Graph.Entry V g x i → Graph.Entry V g y i → x=y

theorem check_Fits [Nonempty U] (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => Fits V (f0 z) (f1 z) (f2 z)) := by unfold Fits;kp_form

theorem Injection.fits (e : Injection V a w g) : Fits V a w g :=
  ⟨e.1,fun _ h _ _ _ _ p q => e.2.1 h p q,fun _ _ _ _ _ _ => e.2.2 _ _ _⟩

def Bit (V : Relation U) (a g i j : U) :=
  ∃ x, Mem V x a ∧ Graph.Entry V g x i ∧
  ∃ y, Mem V y a ∧ Graph.Entry V g y j ∧ Upto V y x

theorem check_Bit [Nonempty U] (a0 : Term Γ f0) (a1 : Term Γ f1)
    (a2 : Term Γ f2) (a3 : Term Γ f3) :
    Def V Γ (fun z => Bit V (f0 z) (f1 z) (f2 z) (f3 z)) := by unfold Bit;kp_form

def MatchAt (V : Relation U) (w g h x y : U) :=
  ∃ i, Mem V i w ∧ Graph.Entry V g x i ∧ Graph.Entry V h y i

theorem check_MatchAt [Nonempty U] (a0 : Term Γ f0) (a1 : Term Γ f1)
    (a2 : Term Γ f2) (a3 : Term Γ f3) (a4 : Term Γ f4) :
    Def V Γ (fun z => MatchAt V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z)) := by
  unfold MatchAt;kp_form

theorem MatchAt.rev (l : MatchAt V w g h x y) : MatchAt V w h g y x :=
  let ⟨i,m,t,u⟩ := l; ⟨i,m,u,t⟩

def Coincide (V : Relation U) (a b w g h : U) :=
  Fits V a w g ∧ Fits V b w h ∧ ∀ i, Mem V i w → ∀ j, Mem V j w →
    (Bit V a g i j ↔ Bit V b h i j)

namespace Coincide
variable (e0 : Coincide V a b w g h)
include e0

theorem rev : Coincide V b a w h g :=
  ⟨e0.2.1,e0.1,fun _ u _ v => (e0.2.2 _ u _ v).symm⟩

theorem reaches (m : Mem V x a) : ∃ y, Mem V y b ∧ MatchAt V w g h x y := by
  obtain ⟨i,k,u⟩ := e0.1.1 x m
  obtain ⟨y,n,v,_⟩ := (e0.2.2 i k i k).mp ⟨x,m,u,x,m,u,.inr rfl⟩
  exact ⟨y,n,i,k,u,v⟩

theorem preserves (m : Mem V x a) (n : Mem V y b) (p : Mem V u a) (q : Mem V v b)
    (r : MatchAt V w g h x y) (s : MatchAt V w g h u v) (l : Mem V x u)
    (M : KP V) : Mem V y v := by
  obtain ⟨i,t,f,k⟩ := r
  obtain ⟨j,b0,c,d⟩ := s
  obtain ⟨y',n',k',v',q',d',o⟩ := (e0.2.2 _ t _ b0).mp ⟨x,m,f,u,p,c,.inl l⟩
  obtain rfl := e0.2.1.2.2 _ t _ n _ n' k k'
  obtain rfl := e0.2.1.2.2 _ b0 _ q _ q' d d'
  rcases o with o|rfl
  · exact o
  obtain rfl := e0.2.1.2.1 _ n _ t _ b0 k d
  obtain rfl := e0.1.2.2 _ t _ m _ p f c
  exact (M.no_self _ l).elim

theorem eq (M : KP V) [Nonempty U] (l : Head.Trans V a) (r : Head.Trans V b) : a=b := by
  have d : Def V {id} (fun x => Mem V x a → ∀ y, Mem V y b → MatchAt V w g h x y → x=y) := by
    kp_form
  have p := M.induction (.small d) (fun x ih m y n v => by
    apply M.facts.ext
    intro z
    constructor
    · intro i
      have k := l _ m _ i
      obtain ⟨t,j,e⟩ := e0.reaches k
      have u := e0.preserves k j m n e v i M
      exact (ih z i k t j e).symm ▸ u
    intro i
    have k := r _ n _ i
    obtain ⟨t,j,e⟩ := e0.rev.reaches k
    have u := e0.rev.preserves k j n m e v.rev i M
    exact (ih t u j z k e.rev) ▸ u)
  apply M.facts.ext
  intro x
  constructor
  · intro u
    obtain ⟨y,i,j⟩ := e0.reaches u
    exact (p _ u _ i j).symm ▸ i
  intro u
  obtain ⟨y,i,j⟩ := e0.rev.reaches u
  exact p _ i _ u j.rev ▸ i

#print axioms eq
end Coincide
end
end GapStudy.Separation
