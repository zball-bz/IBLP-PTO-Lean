import ZThree.Sections

/-! Extensionality and well-foundedness at arbitrary partial unions.
For internal well-foundedness we first minimize the birth time in the
given order and only then minimize within one stratum. -/
namespace GapStudy.ThreeSort.Local
open Production Function
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {H : Height B}
    {X : Type} {Γ : Ctx M X}
    {S T : M.R → Prop} {V : M.R → View M}
    {x y i j : M.R}

def VisibleRows (V : M.R → View M) :=
  ∀ {X : Type} {Γ : Ctx M X} {i : X → M.R},
    Term Γ.real i → View.Visible Γ (V ∘ i)

namespace Section
variable (p : Section H S) (s : SoundOn H S V)
include p s

theorem linear : Linear M (aggregate S V).has (aggregate S V).lt := by
  constructor
  · rintro i ⟨j,u,d⟩
    exact fun e => (s j u).linear.irrefl _ d ((p.prior s u d).mp e)
  · rintro _ _ _ ⟨_,a,b⟩ ⟨_,l,m⟩ ⟨_,t,u⟩
    exact p.trans s a b l m t u
  rintro x y ⟨i,a,b⟩ ⟨j,l,m⟩
  rcases H.tri (p.inside _ a) (p.inside _ l) with e|rfl|e
  · exact .inl (p.earlier s a b l m e)
  · rcases (s i a).linear.tri _ _ b m with h|h|h
    · exact .inl ⟨_,a,h⟩
    · exact .inr (.inl h)
    exact .inr (.inr ⟨_,a,h⟩)
  exact .inr (.inr (p.earlier s l m a b e))

theorem distinct (a : S i) (b : (V i).has x) (l : S j) (m : (V j).has y)
    (h : H.lt i j) (e : EqualRow (aggregate S V) (aggregate S V) x y) : False := by
  have u : (aggregate (below H j) V).has x := ⟨i,⟨p.inside _ a,h⟩,b⟩
  exact (s j l).fresh x y u m fun z =>
    ((p.previous s l).mem z x u).trans ((e z).trans (p.belongs s l m))

theorem ext (a : (aggregate S V).has x) (b : (aggregate S V).has y)
    (e : EqualRow (aggregate S V) (aggregate S V) x y) : x=y := by
  obtain ⟨i,h,v⟩ := a
  obtain ⟨j,k,t⟩ := b
  rcases H.tri (p.inside _ h) (p.inside _ k) with l|rfl|l
  · exact (p.distinct s h v k t l e).elim
  · exact (s _ h).ext x y v t fun z =>
      (p.belongs s h v).symm.trans ((e z).trans (p.belongs s k t))
  exact (p.distinct s k t h v l (fun z => (e z).symm)).elim

theorem wf (d : VisibleRows V) :
    InternalWF M (aggregate S V).has (aggregate S V).lt := by
  rintro F ⟨x,⟨i,a,t⟩,f⟩
  let P := fun j => S j ∧ ∃ y, (V j).has y ∧ M.upper y F
  have e : Simple (realCtx M) P := by
    refine (p.small (realId M)).and (exR ?_)
    intro Y Δ π m y u
    exact ((d (realId M)).has.test m u).and (Simple.elem u (Term.const F))
  obtain ⟨G,v⟩ := e.realizeR B.low
  obtain ⟨j,_,k,l⟩ := H.wf G ⟨i,p.inside i a,(v i).mpr ⟨a,x,t,f⟩⟩
  obtain ⟨u,b⟩ := (v j).mp k
  obtain ⟨y,z,h,n⟩ := (s j u).wf F b
  refine ⟨_,⟨_,u,z⟩,h,?_⟩
  rintro w ⟨m,d,c⟩ r g
  rcases p.time_le s d c u z r with p'|rfl
  · exact l _ (p.inside _ d) p' ((v _).mpr ⟨d,w,c,g⟩)
  exact n w c ((p.prior s u z).mp r) g

theorem good (d : VisibleRows V) : View.Good B (aggregate S V) := by
  constructor
  · rintro _ ⟨_,a,t⟩
    exact (s _ a).support _ t
  · rintro x y ⟨i,h,v⟩
    obtain ⟨t,k⟩ := (s _ h).bound x y v
    exact ⟨(p.previous s h).has _ t,⟨_,h,k⟩,_,h,(s _ h).above _ _ t k⟩
  · rintro x y ⟨i,h,v⟩
    obtain ⟨t,k⟩ := (s _ h).limited x y v
    exact ⟨t.elim ((p.previous s h).has x) (fun z => ⟨_,h,z⟩),_,h,k⟩
  · exact fun _ _ => p.ext s
  · exact p.linear s
  exact p.wf s d

end Section

#print axioms Section.ext
#print axioms Section.wf
#print axioms Section.good
end GapStudy.ThreeSort.Local
