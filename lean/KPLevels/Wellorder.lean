import KPLevels.Names
import KPSep.RankOrFall

/-! The finite-depth selector already supplies a genuine internal
well-order, as tested by every internal nonempty subset. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def HasLeast (V : Relation U) (d r : U) :=
  ∀ b, (∃ x, Mem V x d ∧ Mem V x b) →
    ∃ x, Mem V x d ∧ Mem V x b ∧ ∀ y, Mem V y d → Mem V y b → ¬Graph.Entry V r y x

namespace Listed
variable (e0 : Listed V a l) (M : KP V)
include e0 M

theorem compare (i : Mem V x a) (j : Mem V y a) :
    Graph.Entry V l x y ∨ Graph.Entry V l y x := by
  obtain ⟨p,d⟩ := M.facts.double x y
  obtain ⟨z,_,_,k,t⟩ := e0.1.2 p ⟨x,i,e0.2 _ i,(d _).mpr (.inl rfl)⟩
  rcases (d z).mp k with rfl|rfl
  · exact .inl (t _ j (e0.2 _ j) ((d _).mpr (.inr rfl)))
  exact .inr (t _ i (e0.2 _ i) ((d _).mpr (.inl rfl)))

theorem trans (i : Mem V x a) (j : Mem V y a) (k : Mem V z a)
    (p : Graph.Entry V l x y) (q : Graph.Entry V l y z) : Graph.Entry V l x z := by
  obtain ⟨u,f⟩ := M.facts.double x y
  obtain ⟨b,h⟩ := M.adjoin u z
  have w := (h _).mpr (.inl ((f _).mpr (.inl rfl)))
  have v := (h _).mpr (.inl ((f _).mpr (.inr rfl)))
  have t := (h _).mpr (.inr rfl)
  obtain ⟨m,_,_,b0,d⟩ := e0.1.2 b ⟨x,i,e0.2 _ i,w⟩
  rcases (h _).mp b0 with s|rfl
  · rcases (f _).mp s with rfl|rfl
    · exact d _ k (e0.2 _ k) t
    obtain rfl := e0.1.1 _ i _ j p (d _ i (e0.2 _ i) w)
    exact q
  obtain rfl := e0.1.1 _ j _ k q (d _ j (e0.2 _ j) v)
  exact p

theorem strict [Nonempty U] : ∃r, Linear V a r ∧ HasLeast V a r := by
  obtain ⟨r,f⟩ := M.relation a a (R:=fun x y => x≠y ∧ Graph.Entry V l x y)
    (D1.bounded (by kp_form))
  refine ⟨r,⟨fun _ _ t => ((f _ _).mp t).2.2.1 rfl,?_,?_⟩,?_⟩
  · intro x y z i j k p q
    obtain ⟨_,_,n,u⟩ := (f _ _).mp p
    obtain ⟨_,_,_,v⟩ := (f _ _).mp q
    exact (f _ _).mpr ⟨i,k,by rintro rfl;exact n (e0.1.1 _ i _ j u v),e0.trans M i j k u v⟩
  · intro x y i j
    by_cases e : x=y
    · exact .inr (.inl e)
    exact (e0.compare M i j).imp (fun t => (f _ _).mpr ⟨i,j,e,t⟩)
      (fun t => .inr ((f _ _).mpr ⟨j,i,Ne.symm e,t⟩))
  rintro b ⟨x,i,v⟩
  obtain ⟨z,j,_,k,d⟩ := e0.1.2 b ⟨x,i,e0.2 _ i,v⟩
  refine ⟨z,j,k,?_⟩
  intro y n s p
  obtain ⟨_,_,e,q⟩ := (f _ _).mp p
  exact e (e0.1.1 _ n _ j q (d _ n (e0.2 _ n) s))

end Listed

theorem KP.wellorder (M : KP V) [Nonempty U] (l : Constructible Truth.checks V) (a : U) :
    ∃r, Linear V a r ∧ HasLeast V a r := by
  obtain ⟨_,t⟩ := M.listed l a
  exact t.strict M

#print axioms KP.wellorder
end
end GapStudy.Separation
