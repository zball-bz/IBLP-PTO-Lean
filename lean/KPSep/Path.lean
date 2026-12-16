import KPSep.Process

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f f0 f1 f2 f3 f4 : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

variable {g i j k : U}

namespace Process
variable {R : Process V} (M : KP V) [Nonempty U]
include M

theorem Run.agree {h : U} (l : Head.Omega V w) (u : R.Run w n b g) (v : R.Run w m c h)
    (s : Mem V n w) (t : Mem V m w) (p : Mem V i w)
    (r : Upto V n i) (q : Upto V m i)
    (a : Mem V x b) (f : Graph.Entry V g i x) (d : Mem V y c) (e : Graph.Entry V h i y) :
    x=y := by
  by_contra diff
  let P := fun k => Mem V k w ∧ Upto V n k ∧ Upto V m k ∧ ∃ x, Mem V x b ∧
    Graph.Entry V g k x ∧ ∃ y, Mem V y c ∧ Graph.Entry V h k y ∧ x≠y
  have test : Def V {id} P := by unfold P;kp_form
  obtain ⟨j,⟨j0,j1,j2,x,x0,x1,y,y0,y1,l0⟩,min0⟩ :=
    M.minimal (.small test) ⟨i,p,r,q,x,a,f,y,d,e,diff⟩
  apply l0
  have o := M.omega_ord l
  have bx := u.2 _ j0 j1 _ x0 x1
  have by0 := v.2 _ j0 j2 _ y0 y1
  rcases ((M.omega_iff l _).mp j0).2.1 with z|⟨k,k0,k1⟩
  · exact R.first bx (u.1.2.1 _ j0 j1 z _ x0 x1) by0 (v.1.2.1 _ j0 j2 z _ y0 y1)
  have a0 := o.1 _ j0 _ k0
  have a1 : Upto V n k := .inl (j1.sub (PairLex.member_ord o s) k0)
  have a2 : Upto V m k := .inl (j2.sub (PairLex.member_ord o t) k0)
  obtain ⟨z,z1,z2⟩ := u.1.1 _ a0 a1
  obtain ⟨r,r1,r2⟩ := v.1.1 _ a0 a2
  obtain rfl : z=r :=
    of_not_not fun h => min0 _ k0 ⟨a0,a1,a2,z,z1,z2,r,r1,r2,h⟩
  exact R.unique (u.2 _ a0 a1 _ z1 z2) bx (u.1.2.2 _ a0 _ j0 j1 k1 _ z1 z2 _ x0 x1)
    by0 (v.1.2.2 _ a0 _ j0 j2 k1 _ r1 r2 _ y0 y1)

theorem Value.single (l : Head.Omega V w) (p : Mem V i w)
    (u : R.Value w i x) (v : R.Value w i y) : x=y := by
  obtain ⟨b,g,u,x0,x1⟩ := u
  obtain ⟨c,h,v,y0,y1⟩ := v
  exact Run.agree M l u v p p p (.inr rfl) (.inr rfl) x0 x1 y0 y1

theorem Value.step (l : Head.Omega V w) (s : Mem V n w) (p : Check.Succ V n m)
    (u : R.Value w n x) (v : R.Value w m y) : R.next x y := by
  obtain ⟨b,g,u,x0,x1⟩ := u
  obtain ⟨c,h,v,y0,y1⟩ := v
  have k := M.omega_next l s p
  have f : Upto V m n := .inl ((p n).mpr (.inr rfl))
  obtain ⟨z,t,e⟩ := v.1.1 _ s f
  obtain rfl := Run.agree M l u v s k s (.inr rfl) f x0 x1 t e
  exact v.1.2.2 _ s _ k (.inr rfl) p _ t e _ y0 y1

#print axioms Value.single
#print axioms Value.step
end Process

end
end GapStudy.Separation
