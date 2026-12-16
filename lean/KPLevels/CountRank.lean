import KPLevels.Pin

/-! The strict predecessors of a pair (x,y) all lie in the
square on max(x,y)+1. Their rank is therefore countable.
No regularity of the uncountable ordinal is needed. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

theorem PairBefore.bound (r : PairBefore V a z t) (p : Corner V a t m x y)
    (o : Head.Ord V a) (M : KP V) (l : Check.Succ V m d) :
    ∃ i, Mem V i d ∧ ∃ j, Mem V j d ∧ Graph.Pair V z i j := by
  obtain ⟨n,i,j,_,_,_,e,q,k⟩ := r.keys
  obtain ⟨rfl,rfl,rfl⟩ := p.unique q M
  obtain ⟨n0,_,_,v,_,h,u⟩ := e
  have le {x} (s : Upto V n x) : Mem V x d := by
    apply (l _).mpr
    rcases k with k|⟨rfl,_⟩
    · exact .inl (s.elim (fun t => o.2 _ p.1 _ k _ t) (fun t => t.symm ▸ k))
    exact s
  exact ⟨i,le h,j,le u,v⟩

namespace Plane
variable (p0 : Plane V a b) (M : KP V) [Nonempty U]
include M

theorem small_rank (l : Head.Omega V w) (q : FirstUncountable V a w)
    (p : (p0.order M).Ranked z t) : Mem V t a := by
  by_contra no
  have a0 := q.1
  have u : Upto V t a := (M.compare a0 p.2.1).imp_right (fun v => v.resolve_right no)
  obtain ⟨m,x,y,t0⟩ := M.corner a0 p0.square p.1
  obtain ⟨g,k⟩ := q.2.2 _ t0.1
  obtain ⟨d,n⟩ := M.successor m
  obtain ⟨f,e⟩ := k.more M l n
  obtain ⟨r,j⟩ := p.2.2
  obtain ⟨C⟩ := M.codec l
  let Reads := fun i k => ∃s, Mem V s b ∧ PairBefore V a s z ∧ Graph.Entry V r s i ∧
    ∃x, Mem V x d ∧ ∃y, Mem V y d ∧ Graph.Pair V s x y ∧ ∃h, Mem V h w ∧
      ∃o, Mem V o w ∧ C.atN k h o ∧ Graph.Entry V f x h ∧ Graph.Entry V f y o
  have test : Def V (up {id} id) (fun z : U × U => Reads z.1 z.2) := by
    unfold Reads
    kp_form
  apply q.2.1
  suffices h : Nonempty (Labeling V a w) from h.elim fun h => h.pin M (M.omega_ord l)
  refine ⟨Reads,test,?_,?_⟩
  · intro i v
    obtain ⟨s,s0,c⟩ := Chain.Match.right _ j (u.sub p.2.1 v)
    have l0 : PairBefore V a s z := s0
    obtain ⟨x,i0,y,j0,t⟩ := l0.bound t0 a0 M n
    obtain ⟨h,h0,f0⟩ := e.1 _ i0
    obtain ⟨o,o0,f1⟩ := e.1 _ j0
    obtain ⟨k,m⟩ := C.all h0 o0
    exact ⟨k,(C.typed m).1,s,(p0.order M).bound s0,l0,c,x,i0,y,j0,t,h,h0,o,o0,m,f0,f1⟩
  rintro i v k vi vv _ ⟨s,_,s0,s1,x,_,y,_,t,h,_,o,_,c,g1,g2⟩
    ⟨s',_,s0',s1',x',_,y',_,t',h',_,o',_,c',g1',g2'⟩
  obtain ⟨rfl,rfl⟩ := C.one c c'
  obtain rfl := e.2.2 _ _ _ g1 g1'
  obtain rfl := e.2.2 _ _ _ g2 g2'
  obtain rfl := (M.facts.pair_eq t).trans (M.facts.pair_eq t').symm
  exact (j.compare s0 (u.sub p.2.1 vi) s1 s0' (u.sub p.2.1 vv) s1').1.mp rfl

include p0 in
theorem inject (l : Head.Omega V w) (q : FirstUncountable V a w) :
    ∃f, Injection V b a f := by
  refine M.inject (GapStudy.Separation.ranked (p0.order M) M) (fun _ m => p0.ranked M m)
    (fun _ _ _ _ p q => p.unique M q) (fun _ _ _ r => p0.small_rank M l q r)
    (fun _ _ _ _ _ p q => p.point M q)

#print axioms small_rank
#print axioms inject
end Plane
end
end GapStudy.Separation
