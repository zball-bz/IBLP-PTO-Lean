import KPLevels.Isomorphism
import JointNext.OldRanks

/-! Both presentations use exactly the same old set, namely the
level at the first uncountable of L. In the ambient presentation
we use only HeadData, since that ordinal might be countable there. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

structure DoubleHead (V : Relation U) [Nonempty U] where
  H : Core V
  a : Obj V
  z : Obj V
  least : FirstUncountable (inL V) a H.natural
  level : RealLevel (inL V) a z

namespace DoubleHead
variable [Nonempty U] (B : DoubleHead V)

abbrev source := nameHead (inL V) B.H.natural B.a B.z
abbrev target := nameHead V B.H.omega B.a.val B.z.val



theorem structure_exists :
    ∃ G : Bare.Ground B.source, G.carrier=B.z ∧ G.height=B.a ∧ G.omega=B.H.natural :=
  by
    letI : Nonempty (Obj V) := ⟨B.H.natural⟩
    exact B.H.class_kp.named_ground B.H.class_vl B.H.same_numbers B.least B.level

noncomputable def ground : Bare.Ground B.source := B.structure_exists.choose
abbrev original := B.ground.toHeadData

theorem original_carrier : B.original.carrier = B.z := B.structure_exists.choose_spec.1
theorem original_omega : B.original.omega = B.H.natural := B.structure_exists.choose_spec.2.2

def old : Old B.source ≃ Old B.target where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,B.z.property.down B.H.kp x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def numbers : Num B.source ≃ Num B.target where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,B.H.natural.property.down B.H.kp x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem old_isomorphism : SameLanguage (part B.source) (part B.target) B.old := by
  constructor
  intro k x y
  match k with
  | 3 | 5 | 7 => exact Subtype.val_inj.symm
  | 0 | 1 | 2 | 4 | 6 | 8 | 9 | _+10 => rfl

theorem inner_view : IsHead (inL V) B.H.natural B.z :=
  by
    letI : Nonempty (Obj V) := ⟨B.H.natural⟩
    exact B.H.class_kp.head B.H.class_vl B.H.same_numbers B.least B.level

theorem inner_omega : Mem V B.H.omega B.z.val :=
  by
    letI : Nonempty (Obj V) := ⟨B.H.natural⟩
    exact ((B.inner_view.ord B.H.class_kp B.H.same_numbers B.least _).mp
      (B.least.omega B.H.class_kp B.H.same_numbers)).1

theorem heights (x : U) : Mem V x B.a.val ↔ Mem V x B.z.val ∧ Head.Ord V x := by
  letI : Nonempty (Obj V) := ⟨B.H.natural⟩
  constructor
  · intro m
    let X : Obj V := ⟨x,B.a.property.down B.H.kp m⟩
    obtain ⟨k,r⟩ := (B.inner_view.ord B.H.class_kp B.H.same_numbers B.least X).mp m
    exact ⟨k,(B.H.same_ord X).mp r⟩
  rintro ⟨m,k⟩
  let X : Obj V := ⟨x,B.z.property.down B.H.kp m⟩
  exact (B.inner_view.ord B.H.class_kp B.H.same_numbers B.least X).mpr
    ⟨m,(B.H.same_ord X).mpr k⟩

noncomputable def lifted : HeadData B.target where
  base := (B.H.kp.retag _ _ _).basic
  carrier := B.z.val
  height := B.a.val
  omega := B.H.omega
  nameA := fun _ => Iff.rfl
  nameHeight := fun _ => Iff.rfl
  nameOmega := fun _ => Iff.rfl
  old := fun _ => Iff.rfl
  trans := (B.H.transitive _).mp B.inner_view.trans
  least := B.H.least
  numbers := fun _ => Iff.rfl
  shared := B.inner_omega
  ordinals := B.heights
  model := B.old_isomorphism.head B.original.model

theorem numbers_iso : SameLanguage (Eliminate.relation B.original)
    (Eliminate.relation B.lifted) B.numbers := by
  constructor
  intro k i j
  have e : B.old (NatPlus.wObj B.original)=NatPlus.wObj B.lifted := by
    apply Subtype.ext
    exact congrArg (fun t : Obj V => t.val) B.original_omega
  have h := B.old_isomorphism.run (BareRun.formula k) (NatPlus.wObj B.original)
    (OldInduction.old B.original i) (OldInduction.old B.original j)
  rw [e] at h
  exact h

#print axioms lifted
#print axioms numbers_iso
end DoubleHead
end
end GapStudy.Separation
