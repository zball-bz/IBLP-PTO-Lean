import KPLevels.DoubleHead

/-! A rank in the shared head excludes a descending sequence
among all ambient reals, even when the ambient model has reals
that are absent in its constructible class. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open OneY.PairPTO OneY.PairPTO.ACA

namespace DoubleHead
variable [Nonempty U] (B : DoubleHead V)

theorem reals (P : Num B.target → Prop) :
    Joint.Old.sets B.lifted P ↔ Reals B.source (P ∘ B.numbers) := by
  letI : Nonempty (Obj V) := ⟨B.H.natural⟩
  constructor
  · rintro ⟨r,m,rfl⟩
    let R : Obj V := ⟨r.val,B.z.property.down B.H.kp r.property⟩
    refine ⟨R,?_,rfl⟩
    intro x l
    let y : Old B.target := ⟨x.val,B.lifted.closed r.property l⟩
    exact m y l
  rintro ⟨r,m,h⟩
  have v : Hered (inL V) B.H.natural B.H.natural := (B.inner_view _).mp B.inner_omega
  have p : Mem (inL V) r B.z := (B.inner_view _).mpr
    (v.sub B.H.class_kp B.H.same_numbers (x:=r) m)
  let R : Old B.target := ⟨r.val,p⟩
  refine ⟨R,?_,?_⟩
  · intro x l
    exact m ⟨x.val,r.property.down B.H.kp l⟩ l
  funext x
  obtain ⟨i,rfl⟩ := B.numbers.surjective x
  exact congrFun h i

theorem carry (Q : Declared.Order) (h : Valid B.source (fun _ => True) (Original.wo Q)) :
    Valid B.target (fun _ => True) (Original.wo Q) := by
  have k := (Bare.valid_translation B.original (Descent.declaredWO Q.dom Q.rel)).mp h
  have v := B.numbers_iso.valid B.reals k
  let H := B.lifted
  have m := Joint.Old.arithmetic H
  letI : Nonempty (Num B.target) := Joint.Old.numbers H
  obtain ⟨x⟩ := Joint.Old.numbers H
  obtain ⟨P,p⟩ := Joint.Old.exists_set H
  obtain ⟨r,t⟩ := (Descent.declared_real m _ _).mp
    (v (fun _ => x) (fun _ => P) (fun _ => p))
  exact (Bare.valid_wo H Q).mpr ⟨r,Joint.Old.outward H t⟩

theorem marked : Schema.Models B.source Schema.Marked := by
  letI : Nonempty (Obj V) := ⟨B.H.natural⟩
  exact Schema.marked_models.mpr ⟨B.H.class_kp.retag _ _ _,tag_constructible B.H.class_vl _ _ _,
    B.H.natural,B.a,B.z,B.H.same_numbers,B.least,B.level,Schema.Tagged.self _ _ _ _⟩

theorem proof (Q : Declared.Order) (h : Bare.proves Schema.Marked Q) :
    Valid B.target (fun _ => True) (Original.wo Q) := by
  letI : Nonempty (Obj V) := ⟨B.H.natural⟩
  exact B.carry Q ((Bare.proof_iff (fun _ e => Schema.marked_first e) Q).mp h _ B.marked)

#print axioms reals
#print axioms carry
#print axioms proof
end DoubleHead
end
end GapStudy.Separation
