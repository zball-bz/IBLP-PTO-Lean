import KPSep.Product

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


/-! An indexed family of reals is kept as a single set of incidences.
The powerset of the numbers is not needed. -/
def Names (V : Relation U) (a w h : U) :=
  ∀ x y, Mem V x a → Mem V y a →
    (∀ k, Mem V k w → (Graph.Entry V h x k ↔ Graph.Entry V h y k)) → x=y

namespace KP
variable [Nonempty U] (M : KP V)
include M

theorem names (a w : U) {R : U → U → Prop} (p : D1 V (up {id} id)
    (fun z : U × U => R z.1 z.2)) (e : ∀ x y, Mem V x a → Mem V y a →
      (∀ k, Mem V k w → (R x k ↔ R y k)) → x=y) :
    ∃ h, Names V a w h := by
  obtain ⟨h,t⟩ := M.relation a w p
  refine ⟨h,fun x y u v d => e x y u v ?_⟩
  intro k l
  have h0 := d k l
  rwa [t,t,and_iff_right u,and_iff_right v,and_iff_right l,and_iff_right l] at h0

theorem name_reals (a w : U) {R : U → U → Prop} (p : Binary V R)
    (d : TotalOn V a R) (s : SingleOn V a R)
    (c : ∀ x y, Mem V x a → R x y → Sub V y w)
    (e : ∀ x y z, Mem V x a → Mem V y a → R x z → R y z → x=y) : ∃ h, Names V a w h := by
  obtain ⟨b,u⟩ := M.image p d s
  obtain ⟨g,f⟩ := M.graph p d s
  let T := fun x k => ∃ z, Mem V z b ∧ Graph.Entry V g x z ∧ Mem V k z
  have k : Def V (up {id} id) (fun z : U × U => T z.1 z.2) := by unfold T;kp_form
  apply M.names a w (D1.bounded k)
  intro x y i j t
  obtain ⟨r,l⟩ := d x i
  obtain ⟨q,v⟩ := d y j
  have m (x r : U) (i : Mem V x a) (l : R x r) (n : U) : T x n ↔ Mem V n r := by
    constructor
    · rintro ⟨z,_,k,s0⟩
      exact s i ((f _ _).mp k).2 l ▸ s0
    exact fun h => ⟨r,(u _).mpr ⟨x,i,l⟩,(f _ _).mpr ⟨i,l⟩,h⟩
  have q0 : r=q := M.facts.ext _ _ fun n => by
    by_cases k : Mem V n w
    · exact (m _ _ i l _).symm.trans ((t _ k).trans (m _ _ j v _))
    exact iff_of_false (fun z => k (c _ _ i l _ z)) (fun z => k (c _ _ j v _ z))
  exact e x y r i j l (q0.symm ▸ v)

#print axioms name_reals
end KP

end
end GapStudy.Separation
