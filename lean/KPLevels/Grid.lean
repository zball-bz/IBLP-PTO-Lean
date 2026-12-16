import KPLevels.Retag

/-! The lexicographic grid for internal ordinal multiplication.
We rank every pair by excluding the least first and second
coordinates of a counterexample. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open OmegaY.PTO.Gap.Thin.Index (Before)

def Spot (V : Relation U) (a b z i j : U) :=
  Mem V i b ∧ Mem V j a ∧ Graph.Pair V z i j

def Earlier (V : Relation U) (a b z t : U) :=
  ∃ i, Mem V i b ∧ ∃ j, Mem V j a ∧ Graph.Pair V z i j ∧
  ∃ u, Mem V u b ∧ ∃ v, Mem V v a ∧ Graph.Pair V t u v ∧ Before V i j u v

theorem check_Spot (v0 : Term Γ f0) (v1 : Term Γ f1)
    (v2 : Term Γ f2) (v3 : Term Γ f3) (v4 : Term Γ f4) :
    Def V Γ (fun z => Spot V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z)) := by
  unfold Spot;kp_form

theorem check_Earlier [Nonempty U] (v0 : Term Γ f0) (v1 : Term Γ f1)
    (v2 : Term Γ f2) (v3 : Term Γ f3) :
    Def V Γ (fun z => Earlier V (f0 z) (f1 z) (f2 z) (f3 z)) := by
  unfold Earlier Before;kp_form

structure Grid (V : Relation U) (a b d : U) : Prop where
  x : Head.Ord V a
  y : Head.Ord V b
  table : ∀z, Mem V z d ↔ ∃i j, Spot V a b z i j

theorem Spot.before (p : Spot V a b z i j) (q : Spot V a b t u v) :
    Earlier V a b z t ↔ Before V i j u v := by
  constructor
  · rintro ⟨_,_,_,_,r,_,_,_,_,s,h⟩
    obtain ⟨rfl,rfl⟩ := p.2.2.injective r
    obtain ⟨rfl,rfl⟩ := q.2.2.injective s
    exact h
  exact fun h => ⟨_,p.1,_,p.2.1,p.2.2,_,q.1,_,q.2.1,q.2.2,h⟩

theorem Spot.mem (p : Spot V a b z i j) (q : Grid V a b d) : Mem V z d :=
  (q.table _).mpr ⟨_,_,p⟩

namespace Grid
variable (G : Grid V a b d) (M : KP V) [Nonempty U]

def order : Chain V where
  node x := Mem V x d
  lt := Earlier V a b
  box _ := d
  nodes := D1.bounded (Def.mem ident (.const _))
  defined := D1.bounded (by kp_form)
  term := .const _
  domain := by
    rintro z t ⟨_,m,_,n,r,_,u,_,v,s,_⟩
    exact ⟨(G.table _).mpr ⟨_,_,m,n,r⟩,(G.table _).mpr ⟨_,_,u,v,s⟩⟩
  bound := by
    rintro z t ⟨_,m,_,n,r,_⟩
    exact (G.table _).mpr ⟨_,_,m,n,r⟩
  trans := by
    rintro z t w ⟨i,m,j,n,r,u,v,x,k,s,h⟩ ⟨_,_,_,_,l,y,p,o,q,e,g⟩
    obtain ⟨rfl,rfl⟩ := s.injective l
    refine ⟨_,m,_,n,r,_,p,_,q,e,?_⟩
    rcases h with h|⟨rfl,h⟩ <;> rcases g with g|⟨rfl,g⟩
    · exact .inl (G.y.2 _ p _ g _ h)
    · exact .inl h
    · exact .inl g
    exact .inr ⟨rfl,G.x.2 _ q _ g _ h⟩
  irrefl := by
    rintro z ⟨_,_,_,_,p,_,_,_,_,q,e⟩
    obtain ⟨rfl,rfl⟩ := p.injective q
    rcases e with h|⟨_,h⟩ <;> exact M.no_self _ h
  line := by
    intro z t v u
    obtain ⟨i,j,p⟩ := (G.table _).mp v
    obtain ⟨x,y,q⟩ := (G.table _).mp u
    rcases M.compare (PairLex.member_ord G.y p.1) (PairLex.member_ord G.y q.1) with h|rfl|h
    · exact .inl ((p.before q).mpr (.inl h))
    · rcases M.compare (PairLex.member_ord G.x p.2.1) (PairLex.member_ord G.x q.2.1) with h|rfl|h
      · exact .inl ((p.before q).mpr (.inr ⟨rfl,h⟩))
      · exact .inr (.inl ((M.facts.pair_eq p.2.2).trans (M.facts.pair_eq q.2.2).symm))
      exact .inr (.inr ((q.before p).mpr (.inr ⟨rfl,h⟩)))
    exact .inr (.inr ((q.before p).mpr (.inl h)))

def Fails (i j : U) := ∃z, Spot V a b z i j ∧ (G.order M).Bad z

theorem fo_fails (u : Term Γ f0) (v : Term Γ f1) :
    FO V Γ (fun z => G.Fails M (f0 z) (f1 z)) := by
  unfold Fails
  apply foSome
  exact (FO.small (check_Spot (.const _) (.const _) (.snd _ _) (u.fst id) (v.fst id))).both
    ((Chain.bad_test M (G.order M)).first.comp (one_map (.snd _ _)))

theorem ranked (l : Mem V z d) : (G.order M).Good z := by
  by_contra h
  obtain ⟨i,j,t⟩ := (G.table _).mp l
  have p : FO V {id} (fun x => ∃y, G.Fails M x y) :=
    foSome (G.fo_fails M (ident.fst _) (.snd _ _))
  obtain ⟨x,⟨j',s⟩,m⟩ := M.minimal p ⟨i,j,z,t,l,h⟩
  have q : FO V {id} (fun y => G.Fails M x y) := G.fo_fails M (.const _) ident
  obtain ⟨y,⟨u,r,e⟩,n⟩ := M.minimal q ⟨j',s⟩
  obtain ⟨w,k,v⟩ := Chain.one_worse M e.1 e.2
  have k' : Earlier V a b w u := k
  obtain ⟨i,h,j,h',g,_,_,_,_,g',d'⟩ := k'
  obtain ⟨rfl,rfl⟩ := r.2.2.injective g'
  have t' : G.Fails M i j := ⟨w,⟨h,h',g⟩,(G.order M).bound k,v⟩
  rcases d' with k|⟨rfl,k⟩
  · exact m _ k ⟨_,t'⟩
  exact n _ k t'

#print axioms ranked
end Grid
end
end GapStudy.Separation
