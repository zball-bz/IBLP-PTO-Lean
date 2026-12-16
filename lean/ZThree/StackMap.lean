import ZThree.LiftRequests

/-! Reassembling a correspondence from its stagewise restrictions.
Membership and precedence are verified separately, since incoming
membership always refers to an earlier stage but precedence may
compare two names born at the same one. -/
namespace GapStudy.ThreeSort.Local
open Production
variable {M : Model} {B : Alphabet M} {H K : Height B}
    {S T : M.R → Prop} {V U : M.R → View M}
    {R : M.R → M.R → Prop} {W : M.R → M.R → M.R → Prop}
    {i j k l x y z : M.R}

def unionMap (S : M.R → Prop) (W : M.R → M.R → M.R → Prop) (x y : M.R) :=
  ∃ i, S i ∧ W i x y

def StageMap (H K : Height B) (V U : M.R → View M)
    (W : M.R → M.R → M.R → Prop) (i j : M.R) :=
  Match (aggregate (below H i) V) (aggregate (below K j) U) (V i) (U j)
    (unionMap (below H i) W) (W i)

structure Fits (H K : Height B) (S T : M.R → Prop) (R : M.R → M.R → Prop) : Prop where
  fwd : ∀ i, S i → ∃ j, T j ∧ R i j
  back : ∀ j, T j → ∃ i, S i ∧ R i j

structure Joined (H K : Height B) (V U : M.R → View M) (S T : M.R → Prop)
    (R : M.R → M.R → Prop) (W : M.R → M.R → M.R → Prop) : Prop where
  source : Section H S
  target : Section K T
  first : SoundOn H S V
  second : SoundOn K T U
  initial : Height.Initial H K R
  fit : Fits H K S T R
  localMap : ∀ i j, S i → T j → R i j → StageMap H K V U W i j

theorem Section.time_mem (p : Section H S) (s : SoundOn H S V)
    (a : S i) (b : (V i).has x) (l : S j) (m : (V j).has y)
    (h : (aggregate S V).mem x y) : H.lt i j := by
  have u := (p.belongs s l m).mp h
  obtain ⟨v,t,d⟩ := ((s _ l).bound _ _ u).1
  obtain rfl := p.birth s a b (p.lower j l v t) d
  exact t.2

namespace Joined
variable (g : Joined H K V U S T R W)
include g

theorem onto : View.Onto (aggregate S V).has (aggregate T U).has (unionMap S W) := by
  constructor
  · rintro _ _ ⟨i,a,b⟩
    obtain ⟨j,t,r⟩ := g.fit.fwd i a
    exact ⟨i,a,(g.localMap i j a t r).left _ _ b⟩
  · rintro _ _ ⟨i,a,b⟩
    obtain ⟨j,t,r⟩ := g.fit.fwd i a
    exact ⟨j,t,(g.localMap i j a t r).right _ _ b⟩
  · rintro x ⟨i,a,b⟩
    obtain ⟨j,t,r⟩ := g.fit.fwd i a
    obtain ⟨y,v⟩ := (g.localMap i j a t r).forth _ b
    exact ⟨y,i,a,v⟩
  · rintro y ⟨j,t,r⟩
    obtain ⟨i,a,b⟩ := g.fit.back j t
    obtain ⟨x,e⟩ := (g.localMap i j a t b).back _ r
    exact ⟨x,i,a,e⟩
  rintro x y z w ⟨i,a,b⟩ ⟨k,c,d⟩
  obtain ⟨j,t,r⟩ := g.fit.fwd i a
  obtain ⟨l,u,q⟩ := g.fit.fwd k c
  have f := g.localMap i j a t r
  have h := g.localMap k l c u q
  constructor
  · rintro rfl
    obtain rfl := g.source.birth g.first a (f.left _ _ b) c (h.left _ _ d)
    exact f.single b d
  rintro rfl
  obtain rfl := g.target.birth g.second t (f.right _ _ b) u (h.right _ _ d)
  obtain rfl := g.initial.inject r q
  exact f.inject b d

theorem iso : View.Iso (aggregate S V) (aggregate T U) (unionMap S W) := by
  refine ⟨g.onto,?_,?_⟩
  · rintro x y z w ⟨i,a,b⟩ ⟨k,c,d⟩
    obtain ⟨j,t,r⟩ := g.fit.fwd i a
    obtain ⟨l,u,q⟩ := g.fit.fwd k c
    have f := g.localMap i j a t r
    have h := g.localMap k l c u q
    have old (v : H.lt i k) : unionMap (below H k) W x y :=
      ⟨i,⟨g.source.inside _ a,v⟩,b⟩
    have p := g.source.belongs (x:=x) g.first c (h.left _ _ d)
    have s := g.target.belongs (x:=y) g.second u (h.right _ _ d)
    constructor
    · intro e
      have v := g.source.time_mem g.first a (f.left _ _ b) c (h.left _ _ d) e
      exact s.mpr ((h.edge _ _ _ _ (old v) d).mp (p.mp e))
    intro e
    have v := g.target.time_mem g.second t (f.right _ _ b) u (h.right _ _ d) e
    exact p.mpr ((h.edge _ _ _ _ (old ((g.initial.ordered r q).mpr v)) d).mpr (s.mp e))
  rintro x y z w ⟨i,a,b⟩ ⟨k,c,d⟩
  obtain ⟨j,t,r⟩ := g.fit.fwd i a
  obtain ⟨l,u,q⟩ := g.fit.fwd k c
  have f := g.localMap i j a t r
  have h := g.localMap k l c u q
  have xi := f.left _ _ b
  have yj := f.right _ _ b
  have zk := h.left _ _ d
  have wl := h.right _ _ d
  have o := g.initial.ordered r q
  constructor
  · intro e
    rcases g.source.time_le g.first a xi c zk e with v|rfl
    · exact g.target.earlier g.second t yj u wl (o.mp v)
    obtain rfl := g.initial.same r q
    exact (g.target.prior g.second u wl).mpr
      ((h.order _ _ _ _ b d).mp ((g.source.prior g.first c zk).mp e))
  intro e
  rcases g.target.time_le g.second t yj u wl e with v|rfl
  · exact g.source.earlier g.first a xi c zk (o.mpr v)
  obtain rfl := g.initial.inject r q
  exact (g.source.prior g.first c zk).mpr
    ((h.order _ _ _ _ b d).mpr ((g.target.prior g.second u wl).mp e))

end Joined
#print axioms Joined.iso
end GapStudy.ThreeSort.Local
