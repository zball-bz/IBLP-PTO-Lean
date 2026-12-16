import KPLevels.Exhaust

/-! A cofinal omega-sequence would combine the specified family
of countability witnesses into a single injection into omega.
The family is chosen in L. The hypothetical sequence is ambient. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def Family (V : Relation U) (a w b h : U) :=
  ∀ i, Mem V i a → ∃g, Mem V g b ∧ Graph.Entry V h i g ∧ Fits V i w g ∧
    ∀ f, Mem V f b → Graph.Entry V h i f → f=g

theorem Family.get (h0 : Family V a w b h) (m : Mem V i a) (k : Mem V g b)
    (e : Graph.Entry V h i g) : Fits V i w g ∧
      ∀ f, Mem V f b → Graph.Entry V h i f → f=g := by
  obtain ⟨d,_,_,q,l⟩ := h0 _ m
  obtain rfl := l _ k e
  exact ⟨q,l⟩

theorem Core.family_up (H : Core V) [Nonempty U] {A : Obj V}
    (q : FirstUncountable (inL V) A H.natural) :
    ∃ b h, Family V A.val H.omega b h := by
  letI : Nonempty (Obj V) := ⟨H.natural⟩
  obtain ⟨B,F,v⟩ := H.class_kp.uniform H.class_vl
    (R:=fun i g => Fits (inL V) i H.natural g) (a:=A)
    (check_Fits (ident.fst id) (.const _) (.snd _ _))
    (fun i m => let ⟨g,h⟩ := q.2.2 _ m; ⟨_,h.fits⟩)
  refine ⟨B.val,F.val,?_⟩
  intro i m
  let I : Obj V := ⟨i,A.property.down H.kp m⟩
  obtain ⟨G,k,e⟩ := v.1 I m
  refine ⟨G.val,k,(H.class_passage.entry F I G).mp e,
    H.fits_up (v.2.2 _ _ e).2.2,?_⟩
  intro f l r
  let X : Obj V := ⟨f,B.property.down H.kp l⟩
  exact congrArg (fun z : Obj V => z.val) (v.2.1 (x:=I) m
    ((H.class_passage.entry F I X).mpr r) e)

namespace Family
variable (m0 : Family V a w b h) (M : KP V) [Nonempty U]
include m0 M

theorem combine (l : Head.Omega V w) (p : Graph.OnDomain V f w)
    (cof : ∀ x, Mem V x a → ∃i y, Graph.Entry V f i y ∧ Mem V y a ∧ Mem V x y) :
    ∃g, Injection V a w g := by
  obtain ⟨C⟩ := M.codec l
  let P := fun x k => ∃i, Mem V i w ∧ ∃j, Mem V j w ∧ C.atN k i j ∧
    ∃ y, Mem V y a ∧ Graph.Entry V f i y ∧ Mem V x y ∧
      ∃ g, Mem V g b ∧ Graph.Entry V h y g ∧ Graph.Entry V g x j
  have d : Def V (up {id} id) (fun z : U × U => P z.1 z.2) := by unfold P;kp_form
  suffices s : Nonempty (Labeling V a w) from s.elim fun s => s.pin M (M.omega_ord l)
  refine ⟨P,d,?_,?_⟩
  · intro x e
    obtain ⟨i,y,v,t,r⟩ := cof _ e
    obtain ⟨g,k,n,q,_⟩ := m0 _ t
    obtain ⟨j,s,b0⟩ := q.1 _ r
    obtain ⟨u,j0⟩ := C.all (p.domain v) s
    exact ⟨u,(C.typed j0).1,i,p.domain v,j,s,j0,y,t,v,r,g,k,n,b0⟩
  rintro x x' k _ _ _ ⟨i,_,j,j0,q,y,t,r,m,g,b0,v,w0⟩
    ⟨i',_,j',_,q',y',_,r',m',g',b',v',w'⟩
  obtain ⟨rfl,rfl⟩ := C.one q q'
  obtain rfl := p.single r r'
  obtain ⟨e,u⟩ := m0.get t b0 v
  obtain rfl := u _ b' v'
  exact e.2.2 _ j0 _ m _ m' w0 w'

theorem bounds (l : Head.Omega V w) (q : FirstUncountable V a w)
    (p : Graph.OnDomain V f w) (r : ∀i y, Graph.Entry V f i y → Mem V y a) :
    ∃z, Mem V z a ∧ ∀i y, Graph.Entry V f i y → Mem V y z := by
  by_contra! no
  apply q.2.1
  apply m0.combine M l p
  intro x m
  obtain ⟨v,k,s⟩ := q.higher M l m
  obtain ⟨i,y,h,t⟩ := no _ k
  have n := r _ _ h
  refine ⟨i,y,h,n,?_⟩
  rcases (M.compare (PairLex.member_ord q.1 n) (PairLex.member_ord q.1 k)).resolve_left t with
    e|e
  · exact e.symm ▸ s
  exact q.1.2 _ n _ e _ s

#print axioms bounds
end Family
end
end GapStudy.Separation
