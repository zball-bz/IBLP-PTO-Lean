import KPLevels.ClassInduct

/-! The internal constructible class is a KP model with exactly
the same ordinals and the same number object. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Formula
namespace Core
variable (H : Core V) [Nonempty U]

def natural : Obj V := ⟨_,H.kp.inL_ord H.ord⟩

include H

theorem class_inductive (a : Obj V) : Head.Inductive (inL V) a ↔ Head.Inductive V a.val := by
  constructor
  · rintro ⟨⟨x,m,e⟩,s⟩
    refine ⟨⟨x.val,m,fun y l => e ⟨y,x.property.down H.kp l⟩ l⟩,?_⟩
    intro x l
    let u : Obj V := ⟨x,a.property.down H.kp l⟩
    obtain ⟨y,h,p⟩ := s u l
    refine ⟨y.val,h,fun z => ⟨?_,?_⟩⟩
    · intro k
      exact ((p ⟨z,y.property.down H.kp k⟩).mp k).imp id (congrArg Subtype.val)
    rintro (k|rfl)
    · exact (p ⟨_,u.property.down H.kp k⟩).mpr (.inl k)
    exact (p u).mpr (.inr rfl)
  rintro ⟨⟨x,m,e⟩,s⟩
  refine ⟨⟨⟨x,a.property.down H.kp m⟩,m,fun y => e y.val⟩,?_⟩
  intro x l
  obtain ⟨y,h,p⟩ := s x.val l
  exact ⟨⟨y,a.property.down H.kp h⟩,h,fun z =>
    (p z.val).trans (or_congr Iff.rfl Subtype.val_inj)⟩

theorem same_numbers : Head.Omega (inL V) H.natural :=
  ⟨(H.class_inductive _).mpr H.least.1,
    fun a e x k => H.least.2 a.val ((H.class_inductive a).mp e) x.val k⟩

theorem transitive (x : Obj V) : Head.Trans (inL V) x ↔ Head.Trans V x.val := by
  constructor
  · intro h y m z l
    exact h ⟨y,x.property.down H.kp m⟩ m ⟨z,(x.property.down H.kp m).down H.kp l⟩ l
  exact fun h y m z l => h y.val m z.val l

theorem same_ord (x : Obj V) : Head.Ord (inL V) x ↔ Head.Ord V x.val := by
  apply and_congr (H.transitive x)
  constructor
  · intro h y m
    let v : Obj V := ⟨y,x.property.down H.kp m⟩
    exact (H.transitive v).mp (h v m)
  exact fun h y m => (H.transitive y).mpr (h _ m)

theorem class_basic : ∀p, Basic true p → Valid (inL V) (fun _ => True) p := by
  intro p q σ ζ _
  cases q with
  | ext =>
    simp (disch:=decide) only [extensional,real_imp,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    intro e
    apply Subtype.ext
    apply H.kp.facts.ext
    intro t
    by_cases m : InL V t
    · exact e ⟨t,m⟩
    exact iff_of_false (fun l => m ((σ 0).property.down H.kp l))
      (fun l => m ((σ 1).property.down H.kp l))
  | empty =>
    simp (disch:=decide) only [emptyAx,Real,real_all,update_self,update_of_ne]
    obtain ⟨x,k,v⟩ := H.least.1.1
    exact ⟨⟨x,H.natural.property.down H.kp k⟩,fun y => v y.val⟩
  | pair =>
    simp (disch:=decide) only [pairAx,Real,real_all,real_iffF,real_alt,bel,update_self,update_of_ne]
    obtain ⟨x,k,h⟩ := (σ 0).property.double H.kp (σ 1).property
    exact ⟨⟨x,k⟩,fun y => (h y.val).trans (or_congr Subtype.val_inj Subtype.val_inj)⟩
  | union =>
    simp (disch:=decide) only [unionAx,Real,real_all,real_iffF,bounded,bel,update_self,update_of_ne]
    obtain ⟨x,k,h⟩ := (σ 0).property.sum H.kp
    refine ⟨⟨x,k⟩,fun y => ?_⟩
    constructor
    · intro l
      obtain ⟨t,m,n⟩ := h.2 _ l
      exact ⟨⟨t,(σ 0).property.down H.kp m⟩,m,n⟩
    rintro ⟨t,m,n⟩
    exact h.1 _ m _ n
  | infinity =>
    refine ⟨H.natural,(Head.inductive_real 0 (by decide) (by decide)).mpr ?_⟩
    rw [update_self]
    exact H.same_numbers.1
  | reg =>
    simp (disch:=decide) only [regAx,real_imp,real_all,Real,update_self,update_of_ne]
    rintro ⟨x,h⟩
    obtain ⟨y,m,l⟩ := H.kp.facts.regular (σ 0).val ⟨x.val,h⟩
    exact ⟨⟨y,(σ 0).property.down H.kp m⟩,m,fun t => l t.val⟩
  | sep m f => exact (real_select f).mpr (H.bounded_separation m σ ζ)

theorem class_kp : KP (inL V) :=
  ⟨H.class_basic,fun p a => H.class_collect p a,fun p => H.class_induction p⟩

def innerCore : Core (inL V) :=
  ⟨H.class_kp,H.natural,H.same_numbers⟩

#print axioms class_kp
#print axioms same_ord
end Core
end
end GapStudy.Separation
