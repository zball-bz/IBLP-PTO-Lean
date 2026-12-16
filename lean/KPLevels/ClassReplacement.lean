import KPLevels.LiftComplexity

/-! One use of ambient conditional separation reads the entire
internal sequence, without first claiming it belongs to L. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
namespace Core
variable (H : Core V) [Nonempty U] {A G : Obj V}
include H

theorem names_up (p : Names (inL V) A H.natural G) : Names V A.val H.omega G.val := by
  intro x y m n t
  let X : Obj V := ⟨x,A.property.down H.kp m⟩
  let Y : Obj V := ⟨y,A.property.down H.kp n⟩
  apply congrArg (fun z : Obj V => z.val) (a₁:=X) (a₂:=Y)
  exact p X Y m n fun i k => (H.class_passage.entry G X i).trans
    ((t _ k).trans (H.class_passage.entry G Y i).symm)

theorem class_replacement (sep : Delta2 V H.omega) (h : Names (inL V) A H.natural G)
    {P : Obj V → Obj V → Prop} (e : Binary2 (inL V) P) (t : TotalOn (inL V) H.natural P)
    (s : SingleOn (inL V) H.natural P)
    (b : ∀i x, Mem (inL V) i H.natural → P i x → Mem (inL V) x A) :
    ∃f, Graph.OnDomain V f H.omega ∧
      (∀i x, Graph.Entry V f i x → Mem V x A.val) ∧
      ∀i x : Obj V, Mem (inL V) i H.natural → (Graph.Entry V f i.val x.val ↔ P i x) := by
  obtain ⟨u,p,q⟩ := ((LiftTerms.first V).up H).two H e
  let R := fun i x => Mem V x A.val ∧ u (i,x)
  have test : Binary2 V R :=
    E2.and H.kp (E2.of_pos (E1.bounded (Def.mem (.snd _ _) (.const _)))) p
  have eq (i x : Obj V) (v : Mem (inL V) i H.natural) : R i.val x.val ↔ P i x :=
    ⟨fun a => (q (i,x)).mp a.2,fun a => ⟨b _ _ v a,(q (i,x)).mpr a⟩⟩
  have total : TotalOn V H.omega R := by
    intro i m
    let I : Obj V := ⟨i,H.natural.property.down H.kp m⟩
    obtain ⟨x,k⟩ := t I m
    exact ⟨_,(eq I _ m).mpr k⟩
  have single : SingleOn V H.omega R := by
    intro i m x y e f
    let I : Obj V := ⟨i,H.natural.property.down H.kp m⟩
    let X : Obj V := ⟨x,A.property.down H.kp e.1⟩
    let Y : Obj V := ⟨y,A.property.down H.kp f.1⟩
    exact congrArg (fun z : Obj V => z.val)
      (s (x:=I) m ((eq I X m).mp e) ((eq I Y m).mp f))
  obtain ⟨g,l⟩ := H.kp.replacement H.least sep (H.names_up h)
    test total single (fun _ _ _ r => r.1)
  obtain ⟨f,n,m⟩ := H.kp.clean H.omega A.val g
  have j (i x) : Graph.Entry V f i x ↔ Mem V i H.omega ∧ R i x := by
    rw [m,l];unfold R;tauto
  refine ⟨f,⟨n,?_⟩,fun _ _ t => ((j _ _).mp t).2.1,?_⟩
  · intro i v
    obtain ⟨x,k⟩ := total i v
    exact ⟨_,(j _ _).mpr ⟨v,k⟩,fun _ r => single v ((j _ _).mp r).2 k⟩
  exact fun i x v => (j _ _).trans ((and_iff_right v).trans (eq i x v))

#print axioms names_up
#print axioms class_replacement
end Core
end
end GapStudy.Separation
