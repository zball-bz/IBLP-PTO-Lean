import KPLevels.Bits
import KPSep.Codes
import KPSep.Pairing

/-! The code at a natural number is read by the internal
surjective pairing mechanism. A visible, nonempty diagonal
distinguishes nonempty initial segments from the empty one. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def NameBit (C : Codec V w) (b f x k : U) :=
  ∃g, Mem V g b ∧ Graph.Entry V f x g ∧
    ∃i, Mem V i w ∧ ∃j, Mem V j w ∧ C.atN k i j ∧ Bit V x g i j

theorem namebit_def [Nonempty U] (C : Codec V w) (b f : U) :
    Def V (up {id} id) (fun z : U × U => NameBit C b f z.1 z.2) := by
  unfold NameBit
  kp_form

theorem namebit_iff (C : Codec V w)
    (r : Uniform V a b f (fun x u => Fits V x w u))
    (m : Mem V x a) (n : Graph.Entry V f x g) (p : C.atN k i j) :
    NameBit C b f x k ↔ Bit V x g i j := by
  constructor
  · rintro ⟨u,_,v,i',_,j',_,e,q⟩
    obtain rfl := r.2.1 m n v
    obtain ⟨rfl,rfl⟩ := C.one p e
    exact q
  intro h
  exact ⟨g,(r.2.2 _ _ n).2.1,n,i,(C.typed p).2.1,j,(C.typed p).2.2,p,h⟩

namespace KP
variable (M : KP V) [Nonempty U]
include M

theorem names_of_inject (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (tr : ∀x, Mem V x a → Head.Trans V x)
    (u : ∀i, Mem V i a → ∃g, Injection V i w g) : ∃h, Names V a w h := by
  obtain ⟨C⟩ := M.codec n
  obtain ⟨b,f,r⟩ := M.uniform l (R:=fun x g => Fits V x w g)
    (check_Fits (ident.fst id) (.const _) (.snd _ _))
    (a:=a) (fun x m => let ⟨g,p⟩ := u x m; ⟨g,p.fits⟩)
  refine M.names a w (R:=NameBit C b f) (D1.bounded (namebit_def C b f)) ?_
  intro x y v t e
  obtain ⟨g,_,j⟩ := r.1 x v
  obtain ⟨h,_,p⟩ := r.1 y t
  have d : Coincide V x y w g h := by
    refine ⟨(r.2.2 _ _ j).2.2,(r.2.2 _ _ p).2.2,?_⟩
    intro i a0 z a1
    obtain ⟨k,m⟩ := C.all a0 a1
    exact (namebit_iff C r v j m).symm.trans
      ((e k (C.typed m).1).trans (namebit_iff C r t p m))
  exact d.eq M (tr _ v) (tr _ t)

theorem w1_names (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (u : FirstUncountable V a w) : ∃h, Names V a w h :=
  M.names_of_inject l n u.1.2 u.2.2

theorem names_surj (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (u : LeastUncountable V a w) : ∃h, Names V a w h :=
  M.w1_names l n ((M.w1_iff n a).mp u)

#print axioms names_of_inject
#print axioms w1_names
#print axioms names_surj
end KP
end
end GapStudy.Separation
