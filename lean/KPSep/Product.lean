import KPSep.First

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


/-! Cartesian products and binary separation are derived here.
No product set is included in the schemes defining KP. -/
def Row (V : Relation U) (a b y : U) :=
  (∀ t, Mem V t y → ∃ x, Mem V x b ∧ Graph.Pair V t a x) ∧
  (∀ x, Mem V x b → ∃ t, Mem V t y ∧ Graph.Pair V t a x)

theorem check_Row [Nonempty U] (x0 : Term Γ f) (y0 : Term Γ g) (z0 : Term Γ h) :
    Def V Γ (fun z => Row V (f z) (g z) (h z)) := by
  unfold Row
  kp_form

namespace KP
variable [Nonempty U] (M : KP V)
include M

theorem row (x b : U) : ∃ y, Row V x b y := by
  have v : Binary V (fun u t => Graph.Pair V t x u) :=
    E1.bounded (PacketTower.pair (.snd _ _) (.const _) (ident.fst id))
  have h : TotalOn V b (fun u t => Graph.Pair V t x u) :=
    fun y _ => ⟨_,M.facts.pair_spec x y⟩
  have k : SingleOn V b (fun u t => Graph.Pair V t x u) :=
    fun _ _ _ _ p q => (M.facts.pair_eq p).trans (M.facts.pair_eq q).symm
  obtain ⟨t,p⟩ := M.image v h k
  refine ⟨t,fun u => (p u).mp,?_⟩
  intro u m
  have e := M.facts.pair_spec x u
  exact ⟨_,(p _).mpr ⟨u,m,e⟩,e⟩

omit [Nonempty U] in
theorem subset_row (p : Row V a b x) (q : Row V a b y) : Sub V x y := by
  intro t k
  obtain ⟨i,s,r⟩ := p.1 _ k
  obtain ⟨u,h,d⟩ := q.2 _ s
  exact (M.facts.pair_eq d).trans (M.facts.pair_eq r).symm ▸ h

theorem product (a b : U) :
    ∃ d, ∀ t, Mem V t d ↔ ∃ x, Mem V x a ∧ ∃ y, Mem V y b ∧ Graph.Pair V t x y := by
  let R := fun x y => Row V x b y
  have g : Binary V R := E1.bounded (check_Row (ident.fst id) (.const _) (.snd _ _))
  have u : SingleOn V a R := fun _ _ _ _ p q =>
    M.facts.ext _ _ fun t => ⟨M.subset_row p q t,M.subset_row q p t⟩
  obtain ⟨s,c⟩ := M.image g (a:=a) (fun x _ => M.row x b) u
  obtain ⟨d,p⟩ := M.union s
  refine ⟨d,fun t => (p t).trans ?_⟩
  constructor
  · rintro ⟨y,l,h⟩
    obtain ⟨x,k,r⟩ := (c _).mp l
    exact ⟨_,k,r.1 _ h⟩
  rintro ⟨x,k,y,l,v⟩
  obtain ⟨e,w⟩ := M.row x b
  obtain ⟨z,a,r⟩ := w.2 y l
  have id := (M.facts.pair_eq r).trans (M.facts.pair_eq v).symm
  exact ⟨e,(c _).mpr ⟨x,k,w⟩,id ▸ a⟩

theorem relation (a b : U) {R : U → U → Prop} (p : D1 V (up {id} id)
    (fun z : U × U => R z.1 z.2)) :
    ∃ d, ∀ x y, Graph.Entry V d x y ↔ Mem V x a ∧ Mem V y b ∧ R x y := by
  have k : D1 V {id} (fun t => ∃ x, Mem V x a ∧ ∃ y, Mem V y b ∧ Graph.Pair V t x y ∧ R x y) := by
    refine D1.some M (.const _) (D1.some M (.const _)
      (D1.and M (D1.bounded (by kp_form)) ?_))
    exact p.comp (add_map (one_map ((Term.snd _ id).fst id)) (Term.snd _ id))
  obtain ⟨w,m⟩ := M.product a b
  obtain ⟨d,h⟩ := k.apart M w
  refine ⟨d,fun x y => ?_⟩
  constructor
  · rintro ⟨t,u,v⟩
    obtain ⟨x',l,y',n,e,r⟩ := ((h _).mp u).2
    obtain ⟨rfl,rfl⟩ := v.injective e
    exact ⟨l,n,r⟩
  rintro ⟨l,n,r⟩
  have g := M.facts.pair_spec x y
  exact ⟨_,(h _).mpr ⟨(m _).mpr ⟨x,l,y,n,g⟩,x,l,y,n,g,r⟩,g⟩

#print axioms relation
end KP

end
end GapStudy.Separation
