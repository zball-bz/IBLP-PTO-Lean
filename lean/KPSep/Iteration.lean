import KPSep.Values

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
variable [Nonempty U] (M : KP V) {R : Process V}
include M

theorem monotone (l : Head.Omega V w) (grow : ∀ x y, R.next x y → Sub V x y)
    (h : Mem V i w) (a : R.Value w i x) :
    ∀ j, Mem V j w → Mem V i j → ∀ y, R.Value w j y → Sub V x y := by
  let P := fun j => Mem V i j → ∀ y, R.Value w j y → Sub V x y
  have d : FO V {id} P :=
    (FO.small (Def.mem (.const i) ident)).imp
      (allF (R:=fun j y => R.Value w j y → Sub V x y)
        ((R.code M w).first.imp (.small (by kp_form))))
  refine M.nat_induct l d ?_ ?_
  · exact fun _ e t => (e _ t).elim
  intro j v ih k r u y f z m
  obtain ⟨t,e⟩ := R.total M l j v
  have b := grow _ _ (e.step M l v r f)
  apply b
  rcases (r _).mp u with q|rfl
  · exact ih q _ e z m
  exact a.single M l h e ▸ m

theorem upper (l : Head.Omega V w) (grow : ∀ x y, R.next x y → Sub V x y)
    (h : Mem V i w) (a : R.Value w i x) (p : Mem V j w) (b : R.Value w j y) :
    Sub V x y ∨ Sub V y x := by
  have o := M.omega_ord l
  rcases M.compare (PairLex.member_ord o h) (PairLex.member_ord o p) with e|rfl|e
  · exact .inl (monotone M l grow h a j p e y b)
  · obtain rfl := a.single M l h b
    exact .inl fun _ v => v
  exact .inr (monotone M l grow p b i h e x a)

end Process

namespace KP
variable [Nonempty U] (M : KP V)
include M

theorem orbit (l : Head.Omega V w) {R : U → U → Prop}
    (h : Binary V R) (tot : ∀ x, ∃ y, R x y)
    (single : ∀ x y z, R x y → R x z → y=z) (a : U) :
    ∃ c, Mem V a c ∧ (∀ x, Mem V x c → ∃y, Mem V y c ∧ R x y) ∧
      ((∀ x y, R x y → Sub V x y) →
        ∀ x y, Mem V x c → Mem V y c → ∃ z, Mem V z c ∧ Sub V x z ∧ Sub V y z) := by
  let P : Process V := {
    ok := fun x => x=x
    start := fun x => x=a
    next := R
    initial := ⟨_,rfl,rfl⟩
    first := fun _ _ _ p _ q => p.trans q.symm
    moves := fun x _ => let ⟨y,q⟩ := tot x; ⟨y,rfl,q⟩
    unique := fun _ _ _ _ _ p _ q => single _ _ _ p q
    root := E1.bounded (Def.eq ident (.const _))
    rule := h
    check := A1.bounded (Def.eq ident ident) }
  obtain ⟨c,e⟩ := M.image (P.positive M (E1.bounded (Def.eq ident ident)) w)
    (P.total M l) (P.single M l)
  refine ⟨c,?_,?_,?_⟩
  · obtain ⟨z,m,t⟩ := l.1.1
    obtain ⟨x,q⟩ := P.total M l z m
    have f : x=a := q.first m t
    exact (e a).mpr ⟨z,m,f ▸ q⟩
  · intro x m
    obtain ⟨i,t,q⟩ := (e x).mp m
    obtain ⟨j,k,s⟩ := l.1.2 _ t
    obtain ⟨y,r⟩ := P.total M l j k
    exact ⟨y,(e _).mpr ⟨j,k,r⟩,q.step M l t s r⟩
  intro g x y t u
  obtain ⟨i,k,p⟩ := (e _).mp t
  obtain ⟨j,o,q⟩ := (e _).mp u
  rcases Process.upper M l g k p o q with a|a
  · exact ⟨y,u,a,fun _ h => h⟩
  exact ⟨x,t,fun _ h => h,a⟩

#print axioms orbit
end KP

end
end GapStudy.Separation
