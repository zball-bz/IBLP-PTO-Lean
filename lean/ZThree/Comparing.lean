import ZThree.Height

/-!
Initial correspondences with graphs available in the model. They
need not be total. Two such correspondences agree at common inputs:
the induction is performed on an admitted family of exceptions.
-/
namespace GapStudy.ThreeSort.Local.Height
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M}
    {A D E H : Height B} {R S T : M.R → M.R → Prop} {x y z a b i j : M.R}

/-- A partial isomorphism of downward closed pieces. The variance
conditions are enough to force uniqueness internally. -/
structure Initial (A D : Height B) (R : M.R → M.R → Prop) : Prop where
  small : Binary (M:=M) R
  typed : ∀ {x y}, R x y → A.has x ∧ D.has y
  forth : ∀ {x y}, R x y → ∀ a, A.has a → A.lt a x → ∃ b, D.lt b y ∧ R a b
  back : ∀ {x y}, R x y → ∀ b, D.has b → D.lt b y → ∃ a, A.lt a x ∧ R a b

def Covers (A : Height B) (R : M.R → M.R → Prop) := ∀ x, A.has x → ∃ y, R x y

namespace Initial
theorem reverse (r : Initial A D R) : Initial D A (flip R) :=
  ⟨fun a b => r.small b a,fun h => (r.typed h).symm,r.back,r.forth⟩

theorem identical (A : Height B) : Initial A A (fun x y => A.has x ∧ x=y) where
  small := fun t u => (A.has_def t).and (Simple.eqR t u)
  typed := by rintro x _ ⟨m,rfl⟩; exact ⟨m,m⟩
  forth := by rintro x _ ⟨m,rfl⟩ y k l; exact ⟨_,l,k,rfl⟩
  back := by rintro x _ ⟨m,rfl⟩ y k l;exact ⟨_,l,k,rfl⟩

theorem agree (r : Initial A D R) (s : Initial A D S)
    (h : R x y) (k : S x z) : y=z := by
  let P := fun a => ∀ b c, R a b → S a c → b=c
  have d : Simple (realCtx M) P := by
    refine allR ?_
    intro X Γ π m b t
    refine allR ?_
    intro Y Δ ρ n c u
    let v := (m.trans n).real (realId M)
    exact (r.small v (n.real t)).imp ((s.small v u).imp (Simple.eqR (n.real t) u))
  refine A.wf.simple B.low d ?_ x (r.typed h).1 y z h k
  intro i _ ih a b p q
  have va := (r.typed p).2
  have vb := (s.typed q).2
  rcases D.tri va vb with l|l|l
  · obtain ⟨u,e,t⟩ := s.back q _ va l
    have pu := (s.typed t).1
    obtain ⟨v,g,w⟩ := r.forth p u pu e
    obtain rfl := ih u pu e v a w t
    exact (D.irrefl _ va g).elim
  · exact l
  obtain ⟨u,e,t⟩ := r.back p _ vb l
  have pu := (r.typed t).1
  obtain ⟨v,g,w⟩ := s.forth q u pu e
  obtain rfl := ih u pu e b v t w
  exact (D.irrefl _ vb g).elim

theorem same (r : Initial A D R) (p : R x y) (q : R x z) : y=z := r.agree r p q

theorem inject (r : Initial A D R) (p : R x y) (q : R z y) : x=z :=
  r.reverse.same p q

theorem ordered (r : Initial A D R) (p : R x y) (q : R a b) : A.lt x a ↔ D.lt y b := by
  constructor
  · intro l
    obtain ⟨u,e,t⟩ := r.forth q _ (r.typed p).1 l
    exact (r.same t p) ▸ e
  intro l
  obtain ⟨u,e,t⟩ := r.back q _ (r.typed p).2 l
  exact (r.inject t p) ▸ e

theorem join (r : Initial A D R) (s : Initial D E S) :
    Initial A E (fun x z => ∃ y, R x y ∧ S y z) where
  small := by
    intro X Γ x z a c
    refine exR ?_
    intro Y Δ π m y t
    exact (r.small (m.real a) t).and (s.small t (m.real c))
  typed := by
    rintro x z ⟨_,h,k⟩
    exact ⟨(r.typed h).1,(s.typed k).2⟩
  forth := by
    rintro x z ⟨y,p,q⟩ a h l
    obtain ⟨b,m,u⟩ := r.forth p _ h l
    obtain ⟨c,t,v⟩ := s.forth q _ (r.typed u).2 m
    exact ⟨_,t,b,u,v⟩
  back := by
    rintro x z ⟨y,p,q⟩ c h l
    obtain ⟨b,m,u⟩ := s.back q _ h l
    obtain ⟨a,t,v⟩ := r.back p _ (s.typed u).1 m
    exact ⟨_,t,b,v,u⟩

theorem least_gap (r : Initial A D R) (miss : ¬ Covers A R) :
    ∃ x, A.has x ∧ (∀ y, ¬R x y) ∧ ∀ a, A.has a → A.lt a x → ∃ b, R a b := by
  have q : Simple (realCtx M) (fun x => ¬∃ y, R x y) := by
    refine Simple.neg (exR ?_)
    intro Y Δ π m y t
    exact r.small (m.real (realId M)) t
  obtain ⟨F,g⟩ := q.realizeR B.low
  have ne : ∃ x, A.has x ∧ M.upper x F := by
    by_contra h
    exact miss fun x a => not_not.mp fun k => h ⟨x,a,(g x).mpr k⟩
  obtain ⟨x,a,t,l⟩ := A.wf F ne
  exact ⟨x,a,fun _ m => (g _).mp t ⟨_,m⟩,fun y b p => not_not.mp fun k =>
    l _ b p ((g y).mpr k)⟩

theorem dominates (r : Initial A D R) (m : A.has x) (n : ∀ u, ¬R x u) (p : R a b) :
    A.lt a x := by
  rcases A.tri (r.typed p).1 m with l|rfl|l
  · exact l
  · exact (n _ p).elim
  obtain ⟨_,_,h⟩ := r.forth p _ m l
  exact (n _ h).elim

theorem rigid (r : Initial A A R) (p : R x y) : x=y :=
  (r.agree (identical A) p ⟨(r.typed p).1,rfl⟩).symm

end Initial

#print axioms Initial.agree
#print axioms Initial.ordered
#print axioms Initial.join
#print axioms Initial.least_gap
end GapStudy.ThreeSort.Local.Height
