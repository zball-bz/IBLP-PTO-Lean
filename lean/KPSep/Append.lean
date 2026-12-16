import KPSep.Path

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

theorem Value.extend (l : Head.Omega V w) (s : Mem V n w) (p : Check.Succ V n m)
    (u : R.Value w n x) : ∃ y, R.Value w m y := by
  obtain ⟨y,k,q⟩ := R.moves (u.ok s)
  obtain ⟨b,g,t,x0,x1⟩ := u
  obtain ⟨c,d⟩ := M.adjoin b y
  let A := fun i z => (Upto V n i ∧ Mem V z b ∧ Graph.Entry V g i z) ∨ (i=m ∧ z=y)
  obtain ⟨f,e⟩ := M.relation w c (R:=A) (D1.bounded (by unfold A;kp_form))
  have B {i z} (a : Upto V n i) (h : Graph.Entry V f i z) :
      Mem V z b ∧ Graph.Entry V g i z :=
    (((e _ _).mp h).2.2.resolve_right fun u => M.suc_not_upto p (u.1 ▸ a)).2
  have C {z} (h : Graph.Entry V f m z) : z=y :=
    (((e _ _).mp h).2.2.resolve_left fun u => M.suc_not_upto p u.1).2
  have o := M.omega_ord l
  have r := M.omega_next l s p
  have v := (d _).mpr (.inr rfl)
  have z := (e m y).mpr ⟨r,v,.inr ⟨rfl,rfl⟩⟩
  refine ⟨y,c,f,⟨⟨?_,?_,?_⟩,?_⟩,v,z⟩
  · intro i h a
    rcases a with a|rfl
    · have i0 : Upto V n i := (p _).mp a
      obtain ⟨t,m,l⟩ := t.1.1 _ h i0
      exact ⟨_,(d _).mpr (.inl m),(e _ _).mpr ⟨h,(d _).mpr (.inl m),.inl ⟨i0,m,l⟩⟩⟩
    exact ⟨y,v,z⟩
  · intro i h a v x _ e
    have a0 := (M.ord_zero v (PairLex.member_ord o s))
    have f := B a0 e
    exact t.1.2.1 _ h a0 v _ f.1 f.2
  · intro i h j u a w0 x' _ e0 y' _ e1
    have i0 : Upto V n i :=
      (p _).mp (a.sub (PairLex.member_ord o r) ((w0 _).mpr (.inr rfl)))
    obtain ⟨d0,v0⟩ := B i0 e0
    rcases a with j0|rfl
    · have j1 : Upto V n j := (p _).mp j0
      obtain ⟨d1,v1⟩ := B j1 e1
      exact t.1.2.2 _ h _ u j1 w0 _ d0 v0 _ d1 v1
    obtain rfl := M.same_pred p w0
    obtain rfl := C e1
    have eq := Run.agree M l t t s s s (.inr rfl) (.inr rfl) d0 v0 x0 x1
    exact eq.symm ▸ q
  intro i h a x _ b0
  rcases a with j|rfl
  · have m : Upto V n i := (p _).mp j
    have e := B m b0
    exact t.2 _ h m _ e.1 e.2
  exact (C b0).symm ▸ k

#print axioms Value.extend
end Process

end
end GapStudy.Separation
