import KPLevels.Grid

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open OmegaY.PTO.Gap.Thin.Index (Times Before)

namespace Grid
variable (G : Grid V a b d) (M : KP V) [Nonempty U]

def Covers (t : U) := ∀i, Mem V i t ↔ ∃z, Mem V z d ∧ (G.order M).Ranked z i

include G M

theorem product : ∃t, Times V a b t ∧ G.Covers M t := by
  let O := G.order M
  have seg : O.Segment d := ⟨fun _ l => l,fun _ _ _ h => O.bound h⟩
  have all : TotalOn V d O.Ranked := fun _ k => G.ranked M k
  obtain ⟨t,_,o,h,_⟩ := Chain.assemble M seg all
  obtain ⟨g,j⟩ := M.graph (GapStudy.Separation.ranked O M) all
    (fun _ _ _ _ p q => p.unique M q)
  obtain ⟨f,r,e⟩ := M.clean d t g
  have s (z i) : Graph.Entry V f z i ↔ Mem V z d ∧ O.Ranked z i := by
    refine (e z i).trans ?_
    exact ⟨fun p => (j _ _).mp p.2.2,fun p =>
      ⟨p.1,(h _).mpr ⟨_,p⟩,(j _ _).mpr p⟩⟩
  have row {i j v} (u : Index.Row V f i j v) :
      ∃ z, Spot V a b z i j ∧ O.Ranked z v := by
    obtain ⟨p,m,z,b0,c0⟩ := u
    obtain ⟨q,k⟩ := (s z v).mp ⟨p,m,c0⟩
    obtain ⟨i',j',p⟩ := (G.table _).mp q
    obtain ⟨rfl,rfl⟩ := b0.injective p.2.2
    exact ⟨_,p,k⟩
  refine ⟨t,⟨G.x,G.y,o,f,?_,?_,?_,?_⟩,h⟩
  · intro p m
    obtain ⟨z,i,q,k⟩ := r _ m
    obtain ⟨x,y,v⟩ := (G.table _).mp q
    exact ⟨x,y,i,⟨v.1,v.2.1⟩,(h _).mpr ⟨_,(s _ _).mp ⟨_,m,k⟩⟩,z,v.2.2,k⟩
  · intro i j p
    have x : Mem V i b ∧ Mem V j a := p
    let z := M.facts.pair i j
    have k := M.facts.pair_spec i j
    have m := (G.table z).mpr ⟨i,j,x.1,x.2,k⟩
    obtain ⟨v,q⟩ := all _ m
    obtain ⟨p,n,e⟩ := (s _ _).mpr ⟨m,q⟩
    exact ⟨v,p,n,z,k,e⟩
  · intro i m
    obtain ⟨z,l,v⟩ := (h _).mp m
    obtain ⟨x,y,k⟩ := (G.table z).mp l
    obtain ⟨p,n,e⟩ := (s _ _).mpr ⟨l,v⟩
    exact ⟨x,y,p,n,z,k.2.2,e⟩
  intro i j v k x y u l
  obtain ⟨z,p,q⟩ := row k
  obtain ⟨w,n,r⟩ := row l
  refine ⟨?_,(q.order M r).symm.trans (p.before n)⟩
  constructor
  · rintro rfl
    obtain rfl := q.point M r
    exact p.2.2.injective n.2.2
  rintro ⟨rfl,rfl⟩
  obtain rfl := (M.facts.pair_eq p.2.2).trans (M.facts.pair_eq n.2.2).symm
  exact q.unique M r

theorem length (p : Mem V u b) (e : G.Covers M t) : Sub V a t := by
  let O := G.order M
  have ok : FO V {id} (fun y => Mem V y a → ∀z, Graph.Pair V z u y →
    ∀i, O.Ranked z i → Upto V i y) := by
    apply FO.imp
    · apply FO.small;kp_form
    apply foAll
    apply FO.imp
    · apply FO.small;kp_form
    apply foAll
    apply FO.imp
    · exact ((GapStudy.Separation.ranked O M).read ((Term.snd _ id).fst id) (.snd _ _)).first
    apply FO.small;kp_form
  have w := M.induction ok (fun y ih m z k i q => by
    by_cases f : y=i
    · exact .inr f
    refine .inl (M.below (PairLex.member_ord G.x m) q.2.1 ?_ f)
    intro j l
    have h := G.x.1 _ m _ l
    have n : Spot V a b (M.facts.pair u j) u j := ⟨p,h,M.facts.pair_spec u j⟩
    have t : Spot V a b z u y := ⟨p,m,k⟩
    have d := (n.before t).mpr (.inr ⟨rfl,l⟩)
    obtain ⟨v,v0,r⟩ := q.left d
    rcases ih _ l h _ n.2.2 _ r with k0|rfl
    · exact q.2.1.1 _ v0 _ k0
    exact v0)
  intro y m
  have h : Spot V a b (M.facts.pair u y) u y := ⟨p,m,M.facts.pair_spec u y⟩
  obtain ⟨i,k⟩ := G.ranked M (h.mem G)
  rcases w _ m _ h.2.2 _ k with l|rfl
  · obtain ⟨s,_,q⟩ := k.right l
    exact (e _).mpr ⟨s,q.1,q⟩
  exact (e _).mpr ⟨_,k.1,k⟩

#print axioms product
#print axioms length
end Grid

theorem KP.multiply (M : KP V) [Nonempty U] (p : Head.Ord V a) (q : Head.Ord V b) :
    ∃t, Times V a b t ∧ ((∃u, Mem V u b) → Sub V a t) := by
  obtain ⟨d,k⟩ := M.product b a
  have G : Grid V a b d := by
    refine ⟨p,q,fun z => (k _).trans ?_⟩
    exact ⟨fun ⟨i,h,j,l,e⟩ => ⟨i,j,h,l,e⟩,fun ⟨i,j,h,l,e⟩ => ⟨i,h,j,l,e⟩⟩
  obtain ⟨t,l,r⟩ := G.product M
  exact ⟨t,l,fun ⟨_,h⟩ => G.length M h r⟩

#print axioms KP.multiply
end
end GapStudy.Separation
