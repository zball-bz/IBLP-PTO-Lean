import KPLevels.ClassSep
import KPLevels.Slots

/-! A single level bounds witnesses for a set of inputs. The
ambient collection uses positive witnesses to their level
membership. This supplies bounded collection inside L. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Formula EdgeCode

theorem KP.ord_bound (M : KP V) [Nonempty U] (b : U) :
    ∃i, Head.Ord V i ∧ ∀ j, Mem V j b → Head.Ord V j → Mem V j i := by
  obtain ⟨c,e⟩ := M.separate b (check_Ord ident)
  obtain ⟨u,h⟩ := M.union c
  have k (x) (l : Mem V x u) : Head.Ord V x := by
    obtain ⟨y,m,t⟩ := (h _).mp l
    exact PairLex.member_ord ((e _).mp m).2 t
  have v : Head.Ord V u := by
    refine ⟨?_,fun x m => (k x m).1⟩
    intro x m y n
    obtain ⟨j,l,t⟩ := (h _).mp m
    exact (h _).mpr ⟨j,l,((e _).mp l).2.1 _ t _ n⟩
  obtain ⟨i,f⟩ := M.successor u
  refine ⟨i,KP.succ_ord v f,?_⟩
  intro j m o
  apply (f j).mpr
  by_cases q : j=u
  · exact .inr q
  exact .inl (M.below o v (fun x l => (h _).mpr ⟨j,(e _).mpr ⟨m,o⟩,l⟩) q)

namespace Core
variable (H : Core V) [Nonempty U]
include H

theorem collect_layer {R : U → U → Prop} (d : Binary V R)
    (h : ∀ x, Mem V x a → ∃y, InL V y ∧ R x y) :
    ∃i b, RealLevel V i b ∧ ∀x, Mem V x a → ∃y, Mem V y b ∧ R x y := by
  let P := fun x i => ∃ b, RealLevel V i b ∧ ∃y, Mem V y b ∧ R x y
  have v : Binary V P := by
    unfold Binary P
    refine E1.exists' H.kp (E1.and H.kp
      (H.real_level.read ((Term.snd _ id).fst id) (.snd _ _)) ?_)
    exact E1.below_some H.kp (.snd _ _) (d.read (((ident.fst id).fst id).fst id) (.snd _ _))
  have t : TotalOn V a P := by
    intro x m
    obtain ⟨y,⟨i,b,k,n⟩,q⟩ := h _ m
    exact ⟨i,b,k,y,n,q⟩
  obtain ⟨s,k⟩ := v.collect H.kp a t
  obtain ⟨i,o,l⟩ := H.kp.ord_bound s
  obtain ⟨b,f⟩ := H.layers i o
  refine ⟨i,b,f,?_⟩
  intro x m
  obtain ⟨j,v,c,r,y,n,g⟩ := k _ m
  exact ⟨y,r.sub H.kp f (l _ v r.ord) _ n,g⟩

theorem class_collect {P : Obj V × Obj V → Prop}
    (d : Def (inL V) (up {id} id) P) (a : Obj V) : Collected (inL V) a P := by
  letI : Nonempty (Obj V) := ⟨a⟩
  obtain ⟨p,m,_,ρ,_,k⟩ := collection_slots d a
  let σ := fun i => (ρ i).val
  let R := fun x y => Sat V p (update (update σ 0 x) 1 y)
  have e (x y : Obj V) : R x.val y.val ↔ P (x,y) := by
    refine Iff.trans ?_ (k x y)
    symm
    apply H.absolute m
    intro i
    by_cases f : i=1
    · subst i;simp
    by_cases h : i=0 <;> simp [σ,f,h]
  have test : Binary V R := by
    apply E1.bounded
    apply Def.apply m (e:=fun i (z : U × U) => update (update σ 0 z.1) 1 z.2 i)
    intro i
    by_cases h : i=1
    · subst i;simp only [update_self];exact .snd _ _
    simp only [update_of_ne h]
    by_cases f : i=0
    · subst i;simp only [update_self];exact ident.fst _
    simp only [update_of_ne f];exact .const _
  intro h
  have v : ∀x, Mem V x a.val → ∃y, InL V y ∧ R x y := by
    intro x l
    let q : Obj V := ⟨x,a.property.down H.kp l⟩
    obtain ⟨y,t⟩ := h q l
    exact ⟨y.val,y.property,(e q y).mpr t⟩
  obtain ⟨i,b,f,l⟩ := H.collect_layer test v
  refine ⟨⟨b,f.isL H.kp⟩,?_⟩
  intro x u
  obtain ⟨y,t,w⟩ := l x.val u
  exact ⟨⟨y,f.inside t⟩,t,(e _ _).mp w⟩

#print axioms class_collect
end Core
end
end GapStudy.Separation
