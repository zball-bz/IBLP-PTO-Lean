import ZThree.StageTest

/-! Combining partial enumerations without needing a cardinal
index or even an ordinal. A supply of indices closed under ordered
pairs with two different tags suffices. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {U : Scope D}
    {a b c i j μ : Obj D} {P Q : Obj D → Prop}

structure Pool (μ : Obj D) : Prop where
  tags : ∃ i j, mem i μ ∧ mem j μ ∧ i≠j
  closed : ∀ i j, mem i μ → mem j μ → mem (pair i j) μ

theorem Pool.occupied (h : Pool μ) : ∃ i, mem i μ := by
  obtain ⟨i,_,p,_⟩ := h.tags
  exact ⟨_,p⟩

theorem level_pool {S : Space D} (l : Limit S) : Pool (level S) := by
  constructor
  · obtain ⟨i,h⟩ := l.1
    obtain ⟨j,k,t⟩ := l.2 _ h
    have p := (at_lt_at h k).mpr t
    exact ⟨_,_,(mem_level _ _).mpr (inside_ordinal.mpr (at_lt h)),
      (mem_level _ _).mpr (inside_ordinal.mpr (at_lt k)),
      fun e => no_self _ (e ▸ ordinal_lt.mpr p)⟩
  intro i j h k
  exact (mem_level _ _).mpr (in_pair l ((mem_level _ _).mp h) ((mem_level _ _).mp k))

def Reaches (U : Scope D) (μ b : Obj D) (P : Obj D → Prop) :=
  ∃ R, Link U R ∧
    (∀ y, mem y b → P y → ∃ i, mem i μ ∧ R i y) ∧
    ∀ i, mem i μ → ∀ y, mem y b → ∀ z, mem z b → R i y → R i z → y=z

theorem Reaches.finish (h : Reaches U μ b P) (u : U.has μ) (v : U.has b)
    (p : ∀ y, mem y b → P y) : Covers U μ b := by
  obtain ⟨_,d,k,t⟩ := h
  exact d.covers u v (fun _ e => k _ e (p _ e)) t

theorem Reaches.weaken (h : Reaches U μ b P) (w : ∀ y, mem y b → Q y → P y) :
    Reaches U μ b Q := by
  obtain ⟨R,d,k,t⟩ := h
  exact ⟨R,d,fun y e q => k _ e (w _ e q),t⟩

theorem Covers.reaches (h : Covers U μ a) (v : U.has a) (b : Obj D) :
    Reaches U μ b (fun y => mem y a) := by
  obtain ⟨g,d,p,q⟩ := h
  let R := fun i y => mem y a ∧ mem (pair i y) g
  refine ⟨R,fun i y => (y.mem (Mark.const v)).and ((Mark.const d).entry i y),?_,?_⟩
  · intro y _ m
    obtain ⟨i,u,e⟩ := p _ m
    exact ⟨i,u,m,e⟩
  exact fun i u y _ z _ p r => q _ u _ p.1 _ r.1 p.2 r.2

theorem Reaches.or (p : Reaches U μ b P) (q : Reaches U μ b Q) (m : Pool μ) (u : U.has μ) :
    Reaches U μ b (fun y => P y ∨ Q y) := by
  obtain ⟨R,d,k,e⟩ := p
  obtain ⟨T,f,l,g⟩ := q
  obtain ⟨a,c,h,v,w⟩ := m.tags
  let J := fun t y => ∃ i, mem i μ ∧ ((t=pair a i ∧ R i y) ∨ (t=pair c i ∧ T i y))
  have z : Link U J := by
    intro X τ t y p q
    refine exMember (Mark.const u) ?_
    intro Y υ π n i b
    exact (((n.mark p).pair (Mark.const (Scope.down u h)) b).and (d b (n.mark q))).or
      (((n.mark p).pair (Mark.const (Scope.down u v)) b).and (f b (n.mark q)))
  refine ⟨J,z,?_,?_⟩
  · rintro y s (p|q)
    · obtain ⟨i,r,t⟩ := k _ s p
      exact ⟨_,m.closed _ _ h r,i,r,.inl ⟨rfl,t⟩⟩
    obtain ⟨i,r,t⟩ := l _ s q
    exact ⟨_,m.closed _ _ v r,i,r,.inr ⟨rfl,t⟩⟩
  rintro t _ y s z o ⟨i,r,⟨rfl,p⟩|⟨rfl,p⟩⟩ ⟨j,_,⟨a',q⟩|⟨a',q⟩⟩
  · obtain rfl := (pair_injective a').2
    exact e _ r _ s _ o p q
  · exact (w (pair_injective a').1).elim
  · exact (w (pair_injective a').1.symm).elim
  obtain rfl := (pair_injective a').2
  exact g _ r _ s _ o p q

theorem singleton_cover (m : Pool μ) (u : U.has μ) (v : U.has b)
    (h : ∀ x y, mem x b → mem y b → x=y) : Covers U μ b := by
  obtain ⟨i,t⟩ := m.occupied
  exact Link.covers (R:=fun _ _ => True)
    (fun p _ => (p.eq p).congr fun _ => by simp) u v
    (fun _ _ => ⟨_,t,trivial⟩) (fun _ _ _ a _ c _ _ => h _ _ a c)

#print axioms Reaches.or
#print axioms level_pool
end GapStudy.ThreeSort.Local.Obj
