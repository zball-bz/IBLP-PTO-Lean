import ZThree.TermTests

/-! Subterms of one code are strictly earlier in the production
order. No externally assigned tree rank is used. -/
namespace GapStudy.ThreeSort.Local.Obj.Terms
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a g h e i x y z μ : Obj D} {r : ℕ} {R : Obj D → Obj D → Prop}

theorem pair_agree (l : before z i) (s : PriorAgreement i g h)
    (p : PairValue g z x) (q : PairValue h z y) : x=y := by
  obtain ⟨u,a,v,b,rfl,m,_,d,n,_,e,rfl⟩ := p
  obtain ⟨u',_,v',_,t,m',_,d',n',_,e',rfl⟩ := q
  obtain ⟨rfl,rfl⟩ := pair_injective t
  exact congrArg₂ pair (s _ (trans a l) _ _ d d') (s _ (trans b l) _ _ e e')

theorem gather_agree (l : before z i) (s : PriorAgreement i g h)
    (p : Gather g z x) (q : Gather h z y) : x=y := by
  refine extensional fun a => ⟨fun b => ?_,fun b => ?_⟩
  · obtain ⟨k,m,e⟩ := p.2 _ b
    obtain ⟨t,d,w⟩ := q.1 _ m
    exact (s _ (trans (earlier m) l) _ _ e w).symm ▸ d
  obtain ⟨k,m,e⟩ := q.2 _ b
  obtain ⟨t,d,w⟩ := p.1 _ m
  exact s _ (trans (earlier m) l) _ _ w e ▸ d

theorem action_agree (d : PartialMap W r R) (v : Onto μ a e)
    (w : W.has g) (a' : W.has x) (b : W.has y)
    (l : before z i) (s : PriorAgreement i g h) (n : ℕ)
    (p : Action μ a e R g z x n) (q : Action μ a e R h z y n) : x=y := by
  rcases n with _|(_|(_|(_|n)))
  · exact p.2.symm.trans q.2
  · exact v.2 _ p.1 _ p.2.1 _ q.2.1 p.2.2 q.2.2
  · exact pair_agree l s p q
  · obtain ⟨u,_,m,t⟩ := p
    obtain ⟨u',_,m',t'⟩ := q
    obtain rfl := s z l _ _ m m'
    exact d.unique (m.right w) a' b t t'
  exact gather_agree l s p q

theorem operation (s : Rules W r) (n : Numerical W) (d : PartialMap W r R)
    (l : W.has μ) (w : W.has a) (c : W.has e) (v : Onto μ a e) :
    PositiveOp W r μ (Computes μ a e R) := by
  refine ⟨l,fun _ _ _ _ _ h t u => compute_test s n d l w c h t u,
    fun _ _ _ _ h t => compute_up h t,?_⟩
  rintro g h _ x y p _ _ b q t ⟨i,_,z,m,rfl,r⟩ ⟨j,_,z',_,e,k⟩
  obtain ⟨l,rfl⟩ := pair_injective e
  obtain rfl := tag_injective _ l
  exact action_agree d v p b q m t i r k

#print axioms operation
end GapStudy.ThreeSort.Local.Obj.Terms
