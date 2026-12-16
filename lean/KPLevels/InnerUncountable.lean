import KPLevels.ClassAbsolute
import KPLevels.Theory

/-! The first uncountable ordinal of the inner class need not
be the ambient first uncountable. Uncountability of the latter
is preserved downwards, which suffices to take the least one. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

theorem KP.first_uncountable (M : KP V) [Nonempty U] (o : Head.Ord V a)
    (q : Larger V a w) : ∃i, FirstUncountable V i w ∧ Upto V a i := by
  let P := fun i => Head.Ord V i ∧ ¬∃f, Fits V i w f
  have d : FO V {id} P :=
    (FO.small (check_Ord ident)).both
      (E1.some (P:=fun i f => Fits V i w f) (by kp_form)).first.neg
  have v : P a := ⟨o,fun ⟨_,t⟩ => q (t.clean M)⟩
  obtain ⟨i,⟨k,l⟩,m⟩ := M.minimal d ⟨a,v⟩
  refine ⟨i,⟨k,fun ⟨_,r⟩ => l ⟨_,r.fits⟩,?_⟩,?_⟩
  · intro j h
    have n : ∃f, Fits V j w f := of_not_not fun t =>
      m _ h ⟨PairLex.member_ord k h,t⟩
    obtain ⟨_,t⟩ := n
    exact t.clean M
  exact (M.compare k o).imp_right fun r => r.resolve_right (fun h => m _ h v)

namespace Core
variable (H : Core V) [Nonempty U]
include H

theorem fits_up {a f : Obj V} (h : Fits (inL V) a H.natural f) :
    Fits V a.val H.omega f.val := by
  let B := H.class_passage
  refine ⟨?_,?_,?_⟩
  · intro x m
    let X : Obj V := ⟨x,a.property.down H.kp m⟩
    obtain ⟨i,l,k⟩ := h.1 X m
    exact ⟨i.val,l,(B.entry _ _ _).mp k⟩
  · intro x m i n j k r s
    let X : Obj V := ⟨x,a.property.down H.kp m⟩
    let I : Obj V := ⟨i,H.natural.property.down H.kp n⟩
    let J : Obj V := ⟨j,H.natural.property.down H.kp k⟩
    exact congrArg Subtype.val (h.2.1 X m I n J k ((B.entry f X I).mpr r) ((B.entry f X J).mpr s))
  intro i k x m y n r s
  let X : Obj V := ⟨x,a.property.down H.kp m⟩
  let Y : Obj V := ⟨y,a.property.down H.kp n⟩
  let I : Obj V := ⟨i,H.natural.property.down H.kp k⟩
  exact congrArg Subtype.val (h.2.2 I k X m Y n ((B.entry f X I).mpr r) ((B.entry f Y I).mpr s))

theorem class_first (q : FirstUncountable V a H.omega) :
    ∃i : Obj V, FirstUncountable (inL V) i H.natural ∧ Upto V a i.val := by
  letI : Nonempty (Obj V) := ⟨H.natural⟩
  let A : Obj V := ⟨a,H.kp.inL_ord q.1⟩
  have no : Larger (inL V) A H.natural :=
    fun ⟨_,p⟩ => q.2.1 ((H.fits_up p.fits).clean H.kp)
  obtain ⟨i,m,e⟩ := H.class_kp.first_uncountable ((H.same_ord A).mpr q.1) no
  exact ⟨i,m,e.imp id (congrArg Subtype.val)⟩

theorem class_KL (q : FirstUncountable V a H.omega) : Schema.Models (inL V) Schema.KL := by
  letI : Nonempty (Obj V) := ⟨H.natural⟩
  obtain ⟨i,m,_⟩ := H.class_first q
  exact Schema.kl_models.mpr ⟨H.class_kp,H.class_vl,_,i,H.same_numbers,m⟩

end Core

theorem Schema.inner_KL [Nonempty U] (m : Models V K) : Models (inL V) KL := by
  obtain ⟨M,w,a,n,q⟩ := k_models.mp m
  exact Core.class_KL (H:=⟨M,w,n⟩) q

#print axioms Core.class_first
#print axioms Schema.inner_KL
end
end GapStudy.Separation
