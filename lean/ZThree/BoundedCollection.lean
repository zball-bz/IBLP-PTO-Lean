import ZThree.Selectors

/-!
Collection on a stable cutoff. Even partial relations on the
smaller universe are collected when their test is bounded over
the larger of the two windows. An unbounded family of first
witnesses would enumerate the entire cutoff inside that window.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {μ a b c f : Obj D}
    {T U V : Space D} {R P : Obj D → Obj D → Prop}

def Collects (W : Scope D) (a : Obj D) (R : Obj D → Obj D → Prop) :=
  ∃ b, W.has b ∧ ∀ x, mem x a → (∃ y, W.has y ∧ R x y) → ∃ y, mem y b ∧ R x y

def Combined (μ a f b : Obj D) (P : Obj D → Obj D → Prop) (i y : Obj D) :=
  ∃ j, mem j μ ∧ ∃ k, mem k μ ∧ i=pair j k ∧
  ∃ x, mem x a ∧ mem (pair j x) f ∧ ∃ w, mem w b ∧ Select P x w ∧ Point w k y

theorem combined_def {W : Scope D}
    (u : W.has μ) (v : W.has a) (h : W.has f) (l : W.has b) (p : Link W P) :
    Link W (Combined μ a f b P) := by
  intro X τ i y t d
  refine exMember (Mark.const u) ?_
  intro Y υ π m j g
  refine exMember (Mark.const u) ?_
  intro Z κ ρ n k r
  let q := m.trans n
  refine ((q.mark t).pair (n.mark g) r).and (exMember (Mark.const v) ?_)
  intro I ξ σ o x z
  refine ((Mark.const h).entry ((n.trans o).mark g) z).and (exMember (Mark.const l) ?_)
  intro J ζ δ w b e
  let c := o.trans w
  exact (p.select (w.mark z) e).and (point_def e (c.mark r) ((q.trans c).mark d))

theorem combined_unique {j y z : Obj D} (h : Onto μ a f)
    (p : Combined μ a f b (Test μ c b R) j y)
    (q : Combined μ a f b (Test μ c b R) j z) : y=z := by
  obtain ⟨i,u,k,l,rfl,x,m,e,w,_,s,t⟩ := p
  obtain ⟨i',_,k',_,d,x',m',e',w',_,s',t'⟩ := q
  obtain ⟨rfl,rfl⟩ := pair_injective d
  obtain rfl := h.2 _ u _ m _ m' e e'
  obtain rfl := First.unique s s'
  exact s.1.unique l t t'

omit [OrderedBasis D] in
theorem outside_before {x y : Obj D} (p : Inside T x) (q : ¬Inside T y) :
    before x y := by
  rcases tri x y with l|l|l
  · exact l
  · exact (q (l ▸ p)).elim
  exact (q (p.before l)).elim

theorem CutOff.collect (h : CutOff μ T U V) (m : Pool μ)
    (d : Link (.atLimit V h.high) R) (v : Inside T a) :
    Collects (.atLimit T (h.limit m)) a R := by
  let W := Scope.atLimit V h.high
  let P := Test μ (level T) (level U) R
  have t := (Height.Lt.trans h.lt h.rise)
  have u : W.has μ := h.base.up h.rise.1
  have c : W.has (level T) := level_lower t
  have b : W.has (level U) := level_lower h.rise
  have p : Link W P := test_def u c b d
  obtain ⟨f,k,l⟩ := h.indexed v m
  have g : Link W (Combined μ a f (level U) P) := combined_def u (show W.has a from v.up t.1)
    (show W.has f from Inside.up k h.rise.1) b p
  by_contra n
  apply h.miss
  refine g.covers u c ?_ (fun _ _ _ _ _ _ r s => combined_unique l r s)
  intro z e
  obtain ⟨A,r,w⟩ := earlier_stage (h.limit m) ((mem_level _ _).mp e)
  have q : ∃ x, mem x a ∧ (∃ y, Inside T y ∧ R x y) ∧ ¬∃ y, mem y (level A) ∧ R x y := by
    by_contra a'
    exact n ⟨level A,level_lower r,fun x m e => not_not.mp fun e' => a' ⟨x,m,e,e'⟩⟩
  obtain ⟨x,lx,⟨y,ly,i⟩,j⟩ := q
  obtain ⟨i₀,hi,fi⟩ := l.1 x lx
  obtain ⟨g,hg,v⟩ := h.covers ly m
  have yes : ∃ w, P x w :=
    ⟨pair y g,y,(mem_level _ _).mpr ly,i,g,(mem_level _ _).mpr hg,rfl,v⟩
  obtain ⟨w₀,k₀⟩ := p.first yes
  obtain ⟨y',ly',i',g',hg',e',s'⟩ := k₀.1
  have hy := (mem_level _ _).mp ly'
  have before' := outside_before w (y:=y') fun t => j ⟨_,(mem_level _ _).mpr t,i'⟩
  obtain ⟨j₀,hj,fj⟩ := s'.1 _ before'
  subst w₀
  have inside := in_pair h.low (hy.up h.lt.1) ((mem_level _ _).mp hg')
  exact ⟨_,m.closed _ _ hi hj,_,hi,_,hj,rfl,_,lx,fi,_,(mem_level _ _).mpr inside,
    k₀,point_pair.mpr ⟨before',fj⟩⟩

#print axioms CutOff.collect
end GapStudy.ThreeSort.Local.Obj
