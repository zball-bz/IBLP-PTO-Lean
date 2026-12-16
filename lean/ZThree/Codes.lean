import ZThree.Basic

/-!
Abstract pairing of indices. The numerical instance uses the actual
pairing graph over the interpreted natural numbers. Limit sections
provide another instance through ordinary set-theoretic pairing.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
open OmegaY.PTO.Gap.SetTree (pair_inj)
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {μ a b : Obj D} {R : Obj D → Obj D → Obj D → Prop}

structure Codec (W : Scope D) (μ : Obj D) (R : Obj D → Obj D → Obj D → Prop) : Prop where
  test : Triple W R
  total : ∀ i j, mem i μ → mem j μ → ∃ k, mem k μ ∧ R i j k
  inject : ∀ i j k l t, mem i μ → mem j μ → mem k μ → mem l μ → mem t μ →
    R i j t → R k l t → i=k ∧ j=l

def Pairable (W : Scope D) (μ : Obj D) := W.has μ ∧ ∃ R, Codec W μ R

theorem Numerical.pairable (n : Numerical W) : Pairable W (omegaObj D) := by
  refine ⟨n.omega,pack,pack_def n,?_,?_⟩
  · intro i j a b
    obtain ⟨x,rfl⟩ := (numbers _).mp a
    obtain ⟨y,rfl⟩ := (numbers _).mp b
    exact ⟨_,nat_mem _ _,(pack_eq _ _ _ _).mpr rfl⟩
  intro i j k l t a b c d e g h
  obtain ⟨i,rfl⟩ := (numbers _).mp a
  obtain ⟨j,rfl⟩ := (numbers _).mp b
  obtain ⟨k,rfl⟩ := (numbers _).mp c
  obtain ⟨l,rfl⟩ := (numbers _).mp d
  obtain ⟨t,rfl⟩ := (numbers _).mp e
  obtain ⟨rfl,rfl⟩ := pair_inj D.B.ar (((pack_eq _ _ _ _).mp g).trans ((pack_eq _ _ _ _).mp h).symm)
  exact ⟨rfl,rfl⟩

theorem Pool.pairable (p : Pool μ) (t : W.has μ) : Pairable W μ :=
  ⟨t,fun i j k => k=pair i j,fun h k l => l.pair h k,
    fun _ _ a b => ⟨_,p.closed _ _ a b,rfl⟩,
    fun _ _ _ _ _ _ _ _ _ _ u v => pair_injective (u.symm.trans v)⟩

abbrev Countable (W : Scope D) (a : Obj D) := Covers W (omegaObj D) a

theorem product_cover (p : Pairable W μ) (u : W.has a) (v : W.has b)
    (c : Covers W μ a) (d : Covers W μ b) : Covers W μ (product a b) := by
  obtain ⟨m,R,k⟩ := p
  obtain ⟨f,r,h,o⟩ := c
  obtain ⟨g,s,l,t⟩ := d
  let F := fun z y => ∃ i, mem i μ ∧ ∃ j, mem j μ ∧ R i j z ∧
    ∃ x, mem x a ∧ mem (pair i x) f ∧ ∃ w, mem w b ∧ mem (pair j w) g ∧ y=pair x w
  have q : Link W F := by
    intro X τ z y p e
    refine exMember (Mark.const m) ?_
    intro Y υ π n i w
    refine exMember (Mark.const m) ?_
    intro Z κ ρ b j a
    let c := n.trans b
    refine (k.test (b.mark w) a (c.mark p)).and (exMember (Mark.const u) ?_)
    intro I ξ σ l x d
    refine ((Mark.const r).entry ((b.trans l).mark w) d).and (exMember (Mark.const v) ?_)
    intro J ζ δ j y t
    let f := l.trans j
    exact ((Mark.const s).entry (f.mark a) t).and (((c.trans f).mark e).pair (j.mark d) t)
  refine q.covers m (Scope.product u v) ?_ ?_
  · intro y e
    obtain ⟨x,w,a,b,rfl⟩ := (mem_product _ _ _).mp e
    obtain ⟨i,di,q⟩ := h _ a
    obtain ⟨j,dj,g⟩ := l _ b
    obtain ⟨z,dz,p⟩ := k.total _ _ di dj
    exact ⟨_,dz,_,di,_,dj,p,_,a,q,_,b,g,rfl⟩
  rintro z dz _ _ _ _ ⟨i,di,j,dj,p,x,u,f,w,v,g,rfl⟩ ⟨i',di',j',dj',p',x',u',f',w',v',g',rfl⟩
  obtain ⟨rfl,rfl⟩ := k.inject _ _ _ _ _ di dj di' dj' dz p p'
  exact congrArg₂ pair (o _ di _ u _ u' f f') (t _ dj _ v _ v' g g')

#print axioms Numerical.pairable
#print axioms product_cover
end GapStudy.ThreeSort.Local.Obj
