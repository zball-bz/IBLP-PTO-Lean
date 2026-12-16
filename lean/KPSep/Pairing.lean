import KPSep.Traverse

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f f0 f1 f2 f3 f4 : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

variable {g i j k : U}

/-- A definable surjection of the internal naturals onto all
ordered pairs of internal naturals. Coordinate uniqueness is
required. Different times need not denote different pairs. -/
structure Codec (V : Relation U) (w : U) where
  atN : U → U → U → Prop
  test : ∀ {X : Type} {Γ : Set (X → U)} {f g h : X → U},
    Term Γ f → Term Γ g → Term Γ h → Def V Γ (fun z => atN (f z) (g z) (h z))
  full : ∀ n, Mem V n w → ∃ i j, atN n i j
  typed : ∀ ⦃n i j⦄, atN n i j → Mem V n w ∧ Mem V i w ∧ Mem V j w
  one : ∀ ⦃n i j x y⦄, atN n i j → atN n x y → i=x ∧ j=y
  all : ∀ ⦃i j⦄, Mem V i w → Mem V j w → ∃ n, atN n i j

theorem KP.codec [Nonempty U] (M : KP V) (l : Head.Omega V w) : Nonempty (Codec V w) := by
  obtain ⟨z,t,e⟩ := l.1.1
  let R := M.walk l t
  have d : Binary V (R.Value w) := M.walk_value l t
  obtain ⟨c,k⟩ := M.image d (R.total M l) (R.single M l)
  obtain ⟨g,p⟩ := M.graph d (R.total M l) (R.single M l)
  let A n i j := ∃x, Mem V x c ∧ Graph.Entry V g n x ∧ Graph.Pair V x i j
  refine ⟨A,?_,?_,?_,?_,?_⟩
  · intro X Γ f g h a b c
    unfold A
    kp_form
  · intro n m
    obtain ⟨x,y⟩ := R.total M l n m
    have a : Couple V w x := y.ok m
    obtain ⟨i,_,j,_,r⟩ := a
    exact ⟨i,j,x,(k _).mpr ⟨_,m,y⟩,(p _ _).mpr ⟨m,y⟩,r⟩
  · rintro n i j ⟨x,_,f,r⟩
    obtain ⟨m,u⟩ := (p _ _).mp f
    have a : Couple V w x := u.ok m
    obtain ⟨_,b,_,d,g⟩ := a
    obtain ⟨rfl,rfl⟩ := r.injective g
    exact ⟨m,b,d⟩
  · rintro n i j a b ⟨x,_,q,u⟩ ⟨y,_,k,r⟩
    obtain ⟨m,v⟩ := (p _ _).mp q
    obtain rfl := v.single M l m ((p _ _).mp k).2
    exact u.injective r
  intro i j a b
  obtain ⟨n,m,x,u,v⟩ := M.walk_all l t e a b
  exact ⟨n,x,(k _).mpr ⟨_,m,u⟩,(p _ _).mpr ⟨m,u⟩,v⟩

#print axioms KP.codec

end
end GapStudy.Separation
