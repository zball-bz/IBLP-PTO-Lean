import KPLevels.OrdinalMarkers

/-! Name the constructible head in an otherwise arbitrary
model of K. Uniformly in each model this is just an expansion
by definitions. It imposes no countability restriction on the
constructible first uncountable as computed in the ambient model. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Formula

namespace Schema

def KNamed : Set Formula := insert lMarker K

theorem named_first {p : Formula} (h : p ∈ KNamed) : p.firstOrder :=
  Or.elim h (fun e => e.symm ▸ lMarker_first) k_first

variable [Nonempty U]

theorem named_models : Models V KNamed ↔ Models V K ∧
    ∃ w a z, Head.Omega V w ∧ FirstL V a w ∧ RealLevel V a z ∧ Tagged V w a z := by
  constructor
  · intro h
    obtain ⟨a,g,z,w,k,n,q,t⟩ := lMarker_real.mp
      (h _ (.inl rfl) (fun _ => Classical.arbitrary U) (fun _ _ => False) (fun _ => trivial))
    exact ⟨fun _ p => h _ (.inr p),w,a,z,n,q,⟨g,t⟩,k⟩
  rintro ⟨u,w,a,z,n,q,⟨g,e⟩,t⟩ p (rfl|l)
  · exact fun _ _ _ => lMarker_real.mpr ⟨a,g,z,w,t,n,q,e⟩
  exact u _ l

theorem name_K (m : Models V K) :
    ∃ W : Relation U, Mem V=Mem W ∧ Models W KNamed := by
  obtain ⟨M,w,b,n,q⟩ := k_models.mp m
  let H : Core V := ⟨M,w,n⟩
  obtain ⟨a,e,_⟩ := H.class_first q
  have k := (H.first_abs a).mp e
  obtain ⟨z,v,_⟩ := M.layers k.1
  let W := nameHead V w a.val z
  have u : Models W K := k_models.mpr ⟨M.retag _ _ _,w,b,n,q⟩
  exact ⟨W,rfl,named_models.mpr ⟨u,w,a.val,z,n,k,v,Tagged.self _ _ _ _⟩⟩

omit [Nonempty U] in
theorem forget_K (h : Models V KNamed) : Models V K := fun _ e => h _ (.inr e)

theorem marked_named (h : Models V Marked) : Models V KNamed := by
  obtain ⟨M,l,w,a,z,n,q,e,r⟩ := marked_models.mp h
  have v (x) : InL V x := by
    obtain ⟨i,g,b,k,m⟩ := covers_level l x
    exact ⟨i,b,⟨g,k⟩,m⟩
  have s (x) : LSmall V x w ↔ Small V x w := by
    exact or_congr Iff.rfl (exists_congr fun t => and_iff_right (v t))
  have k := (M.w1_iff n a).mpr q
  have u : FirstL V a w :=
    ⟨k.1,fun d => k.2.1 ((s _).mp d),fun i t => (s _).mpr (k.2.2 i t)⟩
  exact named_models.mpr ⟨k_models.mpr ⟨M,w,a,n,q⟩,w,a,z,n,u,e,r⟩

theorem head_of_named (h : Models V KNamed) : ∃ B : DoubleHead V, V=B.target := by
  obtain ⟨m,w,a,z,n,q,e,r⟩ := named_models.mp h
  obtain ⟨M,_⟩ := k_models.mp m
  let H : Core V := ⟨M,w,n⟩
  let A : Obj V := ⟨_,M.inL_ord q.1⟩
  let Z : Obj V := ⟨_,e.isL M⟩
  let B : DoubleHead V := ⟨H,A,Z,(H.first_abs _).mpr q,(H.class_level A Z).mpr e⟩
  exact ⟨B,r.reduces⟩

#print axioms name_K
#print axioms head_of_named
end Schema
end
end GapStudy.Separation
