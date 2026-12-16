import ZThree.Codes

/-!
Uniform partial enumerations over a set of indices. Collection
produces a bound on all required graphs. Bounded minimization then
picks one for each member. This is internal to W.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {μ a b : Obj D} {r : ℕ}

theorem enumeration_bound (s : Schemas W (r+1)) (m : W.has μ) (u : W.has a)
    (h : ∀ x, mem x a → Covers W μ x) :
    ∃ b, W.has b ∧ ∀ x, mem x a → ∃ g, mem g b ∧ Onto μ x g := by
  have p := (plain_onto (Mark.const m) (Mark.left W) (Mark.right W)).grade true 0
  obtain ⟨b,v,q⟩ := s.collect 0 (by omega) (R:=Onto μ) p u
  exact ⟨b,v,fun _ d => q _ d (h _ d)⟩

def EnumFirst (μ b x g : Obj D) :=
  Select (fun x g => mem g b ∧ Onto μ x g) x g

theorem enum_def (m : W.has μ) (v : W.has b) : Link W (EnumFirst μ b) :=
  Link.select (R:=fun x g => mem g b ∧ Onto μ x g)
    (fun x g => (g.mem (Mark.const v)).and ((Mark.const m).onto x g))

theorem enum_exists (m : W.has μ) (v : W.has b)
    {x : Obj D} (e : ∃ g, mem g b ∧ Onto μ x g) : ∃ g, EnumFirst μ b x g :=
  Link.first (U:=W) (R:=fun x g => mem g b ∧ Onto μ x g)
    (fun x g => (g.mem (Mark.const v)).and ((Mark.const m).onto x g)) e

theorem union_cover (s : Schemas W (r+1)) (p : Pairable W μ) (u : W.has a)
    (h : Covers W μ a) (t : ∀ x, mem x a → Covers W μ x) : Covers W μ (union a) := by
  obtain ⟨m,R,d⟩ := p
  obtain ⟨b,v,l⟩ := enumeration_bound s m u t
  obtain ⟨f,c,q,z⟩ := h
  let F := fun k y => ∃ i, mem i μ ∧ ∃ j, mem j μ ∧ R i j k ∧
    ∃ x, mem x a ∧ mem (pair i x) f ∧ mem y x ∧
    ∃ g, mem g b ∧ EnumFirst μ b x g ∧ mem (pair j y) g
  have w : Link W F := by
    intro X τ k y h e
    refine exMember (Mark.const m) ?_
    intro Y υ π t i a
    refine exMember (Mark.const m) ?_
    intro Z κ ρ n j o
    let m' := t.trans n
    refine (d.test (n.mark a) o (m'.mark h)).and (exMember (Mark.const u) ?_)
    intro L ξ σ r x s
    have p := (m'.trans r).mark e
    refine ((Mark.const c).entry ((n.trans r).mark a) s).and
      ((p.mem s).and (exMember (Mark.const v) ?_))
    intro J ζ δ g G k
    exact (enum_def m v (g.mark s) k).and (k.entry ((r.trans g).mark o) (g.mark p))
  refine w.covers m (Scope.union u) ?_ ?_
  · intro y e
    obtain ⟨x,a,t⟩ := (mem_union _ _).mp e
    obtain ⟨i,h,g⟩ := q x a
    obtain ⟨G,t'⟩ := enum_exists m v (l _ a)
    obtain ⟨j,k,u⟩ := t'.1.2.1 _ t
    obtain ⟨z,b,f⟩ := d.total _ _ h k
    exact ⟨_,b,_,h,_,k,f,_,a,g,t,_,t'.1.1,t',u⟩
  rintro k m y _ z' _ ⟨i,di,j,dj,r,x,a,e,u,g,_,o,f⟩
    ⟨i',di',j',dj',r',x',a',e',u',g',_,o',f'⟩
  obtain ⟨rfl,rfl⟩ := d.inject _ _ _ _ _ di dj di' dj' m r r'
  obtain rfl := z _ di _ a _ a' e e'
  obtain rfl := First.unique (P:=fun g => mem g b ∧ Onto μ x g) o o'
  exact o.1.2.2 _ dj _ u _ u' f f'

theorem countable_union (s : Schemas W (r+1)) (n : Numerical W) (u : W.has a)
    (h : Countable W a) (t : ∀ x, mem x a → Countable W x) : Countable W (union a) :=
  union_cover s n.pairable u h t

#print axioms countable_union
end GapStudy.ThreeSort.Local.Obj
