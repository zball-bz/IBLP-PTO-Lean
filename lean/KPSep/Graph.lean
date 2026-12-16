import KPSep.Sums

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


def GraphOf (V : Relation U) (a : U) (R : U → U → Prop) (g : U) :=
  ∀ x y, Graph.Entry V g x y ↔ Mem V x a ∧ R x y

def Injection (V : Relation U) (a b g : U) :=
  (∀ x, Mem V x a → ∃ y, Mem V y b ∧ Graph.Entry V g x y) ∧
  SingleOn V a (Graph.Entry V g) ∧
  ∀ x x' y, Graph.Entry V g x y → Graph.Entry V g x' y → x=x'

def Larger (V : Relation U) (a b : U) := ¬∃ g, Injection V a b g

namespace KP
variable (M : KP V) [Nonempty U] {R : U → U → Prop}
include M

theorem graph (h : Binary V R) (d : TotalOn V a R) (u : SingleOn V a R) :
    ∃ g, GraphOf V a R g := by
  let C := fun x p => ∃ y, R x y ∧ Graph.Pair V p x y
  have t : Binary V C := by
    unfold C
    refine E1.exists' M ?_
    exact (h.read ((ident.fst id).fst id) (.snd _ _)).and M
      (E1.bounded (by kp_form))
  have e : TotalOn V a C := by
    intro x l
    obtain ⟨y,v⟩ := d x l
    exact ⟨_,y,v,M.facts.pair_spec x y⟩
  have b : SingleOn V a C := by
    rintro x l y z ⟨j,q,p⟩ ⟨k,r,t⟩
    obtain rfl := u l q r
    exact (M.facts.pair_eq p).trans (M.facts.pair_eq t).symm
  obtain ⟨g,f⟩ := M.image t e b
  refine ⟨g,fun x y => ?_⟩
  constructor
  · rintro ⟨p,m,w⟩
    obtain ⟨x',l,y',q,r⟩ := (f _).mp m
    obtain ⟨rfl,rfl⟩ := w.injective r
    exact ⟨l,q⟩
  rintro ⟨l,r⟩
  have z := M.facts.pair_spec x y
  exact ⟨_,(f _).mpr ⟨_,l,_,r,z⟩,z⟩

theorem inject (h : Binary V R) (d : TotalOn V a R) (u : SingleOn V a R)
    (l : ∀ x y, Mem V x a → R x y → Mem V y b)
    (i : ∀ x x' y, Mem V x a → Mem V x' a → R x y → R x' y → x=x') :
    ∃ g, Injection V a b g := by
  obtain ⟨g,f⟩ := M.graph h d u
  refine ⟨g,?_,?_,?_⟩
  · intro x v
    obtain ⟨y,t⟩ := d x v
    exact ⟨y,l _ _ v t,(f _ _).mpr ⟨v,t⟩⟩
  · intro x v y z p q
    exact u v ((f _ _).mp p).2 ((f _ _).mp q).2
  intro x y z p q
  obtain ⟨v,r⟩ := (f _ _).mp p
  obtain ⟨m,t⟩ := (f _ _).mp q
  exact i _ _ _ v m r t

omit [Nonempty U] in
theorem successor (x : U) : ∃ y, Check.Succ V x y := M.adjoin x x

omit M [Nonempty U] in
theorem succ_ord {x y : U} (o : Head.Ord V x) (e : Check.Succ V x y) :
    Head.Ord V y := by
  constructor
  · intro z l w f
    apply (e _).mpr
    rcases (e z).mp l with r|rfl
    · exact .inl (o.1 _ r _ f)
    exact .inl f
  intro z l
  rcases (e z).mp l with r|rfl
  · exact o.2 _ r
  exact o.1

#print axioms graph
#print axioms inject
end KP

end
end GapStudy.Separation
