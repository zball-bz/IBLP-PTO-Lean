import KPLevels.Syntax
import KPSep.Iteration

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

theorem KP.close (M : KP V) [Nonempty U] (l : Head.Omega V w) (seed : U) :
    ∃ c, SafeHull V c ∧ Sub V seed c := by
  obtain ⟨d,k,m,g⟩ := M.orbit l (R:=Widen V) (E1.bounded
    (check_Widen (ident.fst id) (.snd _ _))) M.widen (fun _ _ _ => M.widen_unique) seed
  obtain ⟨c,u⟩ := M.union d
  have sub (x) (e : Mem V x d) : Sub V x c := fun t j => (u t).mpr ⟨x,e,j⟩
  refine ⟨c,⟨?_,?_,?_⟩,sub _ k⟩
  · intro x a y b
    obtain ⟨z,h,p⟩ := (u _).mp a
    obtain ⟨v,j,e⟩ := m _ h
    exact sub _ j _ (e.2.1 _ p _ b)
  · intro x a
    obtain ⟨z,h,p⟩ := (u _).mp a
    obtain ⟨v,j,e⟩ := m _ h
    obtain ⟨t,n,q⟩ := e.2.2.1 _ p
    exact ⟨t,sub _ j _ n,q⟩
  intro x a y b
  obtain ⟨r,h,p⟩ := (u _).mp a
  obtain ⟨s,f,q⟩ := (u _).mp b
  obtain ⟨z,i,rz,sz⟩ := g (fun _ _ e => e.1) _ _ h f
  obtain ⟨v,j,e⟩ := m _ i
  obtain ⟨t,n,tq⟩ := e.2.2.2.1 _ (rz _ p) _ (sz _ q)
  exact ⟨t,sub _ j _ n,tq⟩

theorem Core.ready (H : Core V) [Nonempty U] (i g x : U) :
    ∃ c, SafeHull V c ∧ Mem V H.omega c ∧ Mem V i c ∧ Mem V g c ∧ Mem V x c := by
  obtain ⟨r,p⟩ := H.kp.facts.double i g
  obtain ⟨s,q⟩ := H.kp.facts.double H.omega x
  obtain ⟨z,d⟩ := H.kp.merge r s
  obtain ⟨c,h,k⟩ := H.kp.close H.least z
  exact ⟨c,h,k _ ((d _).mpr (.inr ((q _).mpr (.inl rfl)))),
    k _ ((d _).mpr (.inl ((p _).mpr (.inl rfl)))),
    k _ ((d _).mpr (.inl ((p _).mpr (.inr rfl)))),
    k _ ((d _).mpr (.inr ((q _).mpr (.inr rfl))))⟩

#print axioms Core.ready
end
end GapStudy.Separation
