import KPLevels.Reals

/-! The ranking principle transports from an ordinal to any set
equipped with a set injection into that ordinal. Rank witnesses
and descending sequences are pulled back as actual set graphs. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

structure Reduction (V : Relation U) (d r b q f : U) : Prop where
  left : ∀x, Mem V x d → ∃i, Mem V i b ∧ Graph.Entry V f x i
  right : ∀i, Mem V i b → ∃x, Mem V x d ∧ Graph.Entry V f x i
  link : ∀ ⦃x y i j⦄, Mem V x d → Mem V y d → Graph.Entry V f x i → Graph.Entry V f y j →
    (x=y ↔ i=j) ∧ (Graph.Entry V r x y ↔ Graph.Entry V q i j)

theorem Injection.reduce (p : Injection V d a f) (M : KP V) [Nonempty U] (r : U) :
    ∃b q, Sub V b a ∧ Reduction V d r b q f := by
  obtain ⟨b,h⟩ := M.separate a (P:=fun i => ∃x, Mem V x d ∧ Graph.Entry V f x i) (by kp_form)
  let A := fun i j => ∃x, Mem V x d ∧ Graph.Entry V f x i ∧
    ∃y, Mem V y d ∧ Graph.Entry V f y j ∧ Graph.Entry V r x y
  obtain ⟨q,k⟩ := M.relation b b (R:=A) (D1.bounded (by unfold A;kp_form))
  have mem {x i} (m : Mem V x d) (e : Graph.Entry V f x i) : Mem V i b := by
    obtain ⟨j,n,v⟩ := p.1 _ m
    obtain rfl := p.2.1 m e v
    exact (h _).mpr ⟨n,_,m,e⟩
  refine ⟨b,q,fun _ m => ((h _).mp m).1,?_,fun _ m => ((h _).mp m).2,?_⟩
  · intro x m
    obtain ⟨i,_,u⟩ := p.1 _ m
    exact ⟨i,mem m u,u⟩
  intro x y i j m n e v
  refine ⟨⟨by rintro rfl;exact p.2.1 m e v,by rintro rfl;exact p.2.2 _ _ _ e v⟩,?_⟩
  constructor
  · intro t
    exact (k _ _).mpr ⟨mem m e,mem n v,_,m,e,_,n,v,t⟩
  intro t
  obtain ⟨_,_,u,_,s,z,_,a0,w⟩ := (k _ _).mp t
  obtain rfl := p.2.2 _ _ _ e s
  obtain rfl := p.2.2 _ _ _ v a0
  exact w

namespace Reduction
variable (T : Reduction V d r b q f) (M : KP V)
include T

theorem linear (u : Linear V d r) : Linear V b q := by
  constructor
  · intro i m p
    obtain ⟨x,h,e⟩ := T.right _ m
    exact u.irrefl _ h ((T.link h h e e).2.mpr p)
  · intro i j k m n l p t
    obtain ⟨x,h,e⟩ := T.right _ m
    obtain ⟨y,g,v⟩ := T.right _ n
    obtain ⟨z,w,s⟩ := T.right _ l
    exact (T.link h w e s).2.mp (u.trans _ _ _ h g w ((T.link h g e v).2.mpr p)
      ((T.link g w v s).2.mpr t))
  intro i j m n
  obtain ⟨x,h,e⟩ := T.right _ m
  obtain ⟨y,g,v⟩ := T.right _ n
  exact (u.total x y h g).imp (T.link h g e v).2.mp
    (fun t => t.imp (T.link h g e v).1.mp (T.link g h v e).2.mp)

variable [Nonempty U]
include M

theorem pull_rank (u : Linear V d r) (h : Rank V b q t g) : ∃k, Rank V d r t k := by
  let R := fun x i => ∃ y, Mem V y b ∧ Graph.Entry V f x y ∧ Graph.Entry V g y i
  obtain ⟨p,m⟩ := M.relation d t (R:=R) (D1.bounded (by unfold R;kp_form))
  apply Linear.ranked M (e:=u) (g:=p)
  refine ⟨h.1,?_,?_,?_⟩
  · intro x
    constructor
    · intro l
      obtain ⟨y,a0,e⟩ := T.left _ l
      obtain ⟨i,v,_⟩ := h.2.1.1.2 _ a0
      exact ⟨i,(m _ _).mpr ⟨l,(h.2.1.2 i).mpr ⟨_,v⟩,_,a0,e,v⟩⟩
    rintro ⟨i,v⟩
    exact ((m _ _).mp v).1
  · intro i
    constructor
    · intro l
      obtain ⟨y,e⟩ := (h.2.1.2 _).mp l
      have a0 := h.2.1.1.domain e
      obtain ⟨x,n,s⟩ := T.right _ a0
      exact ⟨x,(m _ _).mpr ⟨n,l,y,a0,s,e⟩⟩
    rintro ⟨x,v⟩
    exact ((m _ _).mp v).2.1
  intro x y i j l n
  obtain ⟨i0,_,s,_,w,p⟩ := (m _ _).mp l
  obtain ⟨j0,_,v,_,z,e⟩ := (m _ _).mp n
  have a := T.link i0 j0 w z
  have b := h.2.2 _ _ _ _ p e
  exact ⟨a.1.trans b.1,⟨fun k => b.2.mp (a.2.mp k.2.2),
    fun t => ⟨i0,j0,a.2.mpr (b.2.mpr t)⟩⟩⟩

theorem pull_fall (u : Linear V d r) (h : Fall V w b q g) : ∃k, Fall V w d r k := by
  let R := fun i x => ∃ y, Mem V y b ∧ Graph.Entry V g i y ∧ Graph.Entry V f x y
  obtain ⟨p,m⟩ := M.relation w d (R:=R) (D1.bounded (by unfold R;kp_form))
  apply Linear.descent M (e:=u) (g:=p)
  refine ⟨?_,?_,fun _ _ l => ((m _ _).mp l).2.1,?_⟩
  · intro i
    constructor
    · intro l
      obtain ⟨y,e,_⟩ := h.1.2 _ l
      obtain ⟨x,n,s⟩ := T.right _ (h.2.1 _ _ e)
      exact ⟨x,(m _ _).mpr ⟨l,n,_,h.2.1 _ _ e,e,s⟩⟩
    rintro ⟨x,k⟩
    exact ((m _ _).mp k).1
  · intro i _ x y l n
    obtain ⟨_,i0,s,_,p,w⟩ := (m _ _).mp l
    obtain ⟨_,j0,v,_,e,z⟩ := (m _ _).mp n
    exact (T.link i0 j0 w z).1.mpr (h.1.single p e)
  intro i j x y a l n
  obtain ⟨_,i0,s,_,p,w⟩ := (m _ _).mp l
  obtain ⟨_,j0,v,_,e,z⟩ := (m _ _).mp n
  exact ⟨j0,i0,(T.link j0 i0 z w).2.mpr (h.2.2 _ _ _ _ a p e)⟩

#print axioms pull_rank
#print axioms pull_fall
end Reduction
end
end GapStudy.Separation
