import ZThree.Exclusion

/-! Read a partial enumeration of an ordinal back as a low relation
between the numerical sort and its height labels, with the same
domain and equalities. -/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {D : Basis M} [Adequate D]
    {X : Type} {Γ : Ctx M X} {S : Space D} {x : X → M.R}
    {g : Obj D}

theorem point_address (p : Term Γ.real x) (d : ∀ w, S.h.has (x w)) :
    Address Γ (fun _ => S) (fun w => ordinal (S.atPoint (x w))) := by
  choose a e using fun w => inside_ordinal.mpr (at_lt (d w))
  refine ⟨a,⟨?_⟩,e⟩
  intro Y Δ π m z t
  let V := fun w => ∃ h : S.model.has (z w),
    located S (place S ⟨z w,h⟩) (x (π w))
  have b : Simple Δ V := by
    refine guard (S.small.has t) ?_
    intro Z Θ ρ n v
    have q : Address Θ (fun _ => S) (fun w => place S ⟨z (ρ w),v w⟩) :=
      ⟨fun w => ⟨_,v w⟩,real (n.real t),fun _ => rfl⟩
    exact q.located (.const S) ((m.trans n).real p)
  refine b.congr fun w => ?_
  constructor
  · rintro ⟨_,_,l⟩
    exact congrArg Subtype.val (place_injective _ ((e _).trans l.symm))
  intro b
  let u : S.Label := ⟨_,b ▸ (a (π w)).property⟩
  have k : u=a (π w) := Subtype.ext b.symm
  exact ⟨u.property,d _,(congrArg (place S) k).trans (e _)⟩

def readsPoint (S : Space D) (g : Obj D) (i : M.N) (x : M.R) :=
  S.h.has x ∧ mem (pair (natObj D i) (ordinal (S.atPoint x))) g

theorem read_points (S : Space D) (g : Obj D) : NumericGraph M (readsPoint S g) := by
  have q : Binary false 0 (fun x y => mem (pair x y) g) :=
    ((constant g).entry (Mark.left _) (Mark.right _)).small.cost
  obtain ⟨A,k⟩ := q
  obtain ⟨U,a,b⟩ := Space.common A (counts D)
  obtain ⟨V,c,d⟩ := Space.common U S
  intro X Γ i x h t
  let P := fun w => mem (pair (natObj D (i w)) (ordinal (S.atPoint (x w)))) g
  have l : Simple Γ (fun w => ∃ _ : S.h.has (x w), P w) := by
    refine guard (S.h.has_def t) ?_
    intro Y Δ π m v
    have f := (number_address D (num (m.num h))).up (Forward.fixed (Space.le_trans b c))
    have e := (point_address (S:=S) (m.real t) v).up (Forward.fixed d)
    exact zero.mp (k (.const V) (.fixed (Space.le_trans a c)) (seen_two f e))
  exact l.congr fun _ => exists_prop

theorem enumerates (h : Onto (omegaObj D) (ordinal S) g) :
    Enumerates M S.h.has (readsPoint S g) := by
  refine ⟨read_points S g,fun _ _ e => e.1,?_,?_⟩
  · intro x p
    obtain ⟨i,m,t⟩ := h.1 _ (ordinal_lt.mpr (at_lt p))
    obtain ⟨n,rfl⟩ := (numbers _).mp m
    exact ⟨n,p,t⟩
  rintro i x y ⟨a,p⟩ ⟨b,q⟩
  have e := h.2 _ (nat_mem _ _) _ (ordinal_lt.mpr (at_lt a)) _ (ordinal_lt.mpr (at_lt b)) p q
  exact Height.cut_injective a b (ordinal_eq.mp e)

theorem small_height (h : Covers .all (omegaObj D) (ordinal S)) : Sized M S.h.has := by
  obtain ⟨g,_,e⟩ := h
  exact ⟨_,enumerates e⟩

#print axioms enumerates
#print axioms small_height
end GapStudy.ThreeSort.Local.Obj
