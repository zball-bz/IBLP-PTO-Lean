import KPLevels.SecondSpectrum

/-! Relativizing the strict positive and strict two-block
definitions to the constructible class preserves their respective
ambient complexities. Parameters are the same underlying sets. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

structure LiftTerms (V : Relation U) (Δ : Set (Y → Obj V)) (Γ : Set (X → U))
    (r : Y → X) : Prop where
  term : ∀ {t}, Term Δ t → ∃ u, Term Γ u ∧ ∀y, u (r y)=(t y).val

namespace LiftTerms
variable {Λ : Set (Y → Obj V)} {ρ : Y → X} (L : LiftTerms V Λ Γ ρ)

theorem first (V : Relation U) : LiftTerms V {id} {id} (fun y : Obj V => y.val) := by
  constructor
  intro t h
  rcases h with rfl|⟨v,e⟩
  · exact ⟨_,ident,fun _ => rfl⟩
  exact ⟨_,Term.const v.val,fun y => congrArg Subtype.val (e y).symm⟩

include L

theorem up (H : Core V) [Nonempty U] :
    LiftTerms V (BoundedDef.up Λ id) (BoundedDef.up Γ id)
      (fun y => (ρ y.1,y.2.val)) := by
  constructor
  intro t h
  obtain ⟨f,w⟩ := h.split H.natural
  rcases w with ⟨v,e⟩|⟨_,e⟩
  · obtain ⟨u,j,p⟩ := L.term v
    subst t
    exact ⟨_,j.fst _,fun y => p y.1⟩
  subst t
  exact ⟨_,.snd _ _,fun _ => rfl⟩

theorem bounded (H : Core V) [Nonempty U] {P : Y → Prop} (m : Def (inL V) Λ P) :
    ∃ Q, Def V Γ Q ∧ ∀y, Q (ρ y) ↔ P y := by
  obtain ⟨p,t,e,h,v⟩ := m
  choose f d w using fun i => L.term (h i)
  exact ⟨_,Def.apply t f d,fun y => (H.absolute t (σ:=fun i => e i y)
    (ρ:=fun i => f i (ρ y)) (fun i => (w _ _).symm) _).symm.trans (v y)⟩

theorem positive (H : Core V) [Nonempty U] {P : Y → Prop} (m : E1 (inL V) Λ P) :
    ∃Q, E1 V Γ Q ∧ ∀y, Q (ρ y) ↔ P y := by
  obtain ⟨p,t,e⟩ := m
  obtain ⟨q,k,l⟩ := (L.up H).bounded H t
  let R := fun x => ∃z, InL V z ∧ q (x,z)
  have d : E1 V Γ R := E1.exists' H.kp
    ((H.read_L (.snd _ _)).and H.kp (E1.bounded k))
  refine ⟨R,d,fun x => Iff.trans ?_ (e _).symm⟩
  exact ⟨fun ⟨z,u,p⟩ => ⟨⟨z,u⟩,(l (x,⟨z,u⟩)).mp p⟩,
    fun ⟨z,a⟩ => ⟨z.val,z.property,(l _).mpr a⟩⟩

theorem two (H : Core V) [Nonempty U] {P : Y → Prop} (m : E2 (inL V) Λ P) :
    ∃Q, E2 V Γ Q ∧ ∀y, Q (ρ y) ↔ P y := by
  obtain ⟨p,t,e⟩ := m
  obtain ⟨q,k,l⟩ := (L.up H).positive H t
  let R := fun x => ∃z, InL V z ∧ ¬ q (x,z)
  have d : E2 V Γ R := E2.exists' H.kp
    ((E2.of_pos (H.read_L (.snd _ _))).and H.kp (E2.of_neg (A1.neg k)))
  refine ⟨R,d,fun x => Iff.trans ?_ (e _).symm⟩
  exact ⟨fun ⟨z,u,p⟩ => ⟨⟨z,u⟩,of_not_not fun h => p ((l (x,⟨z,u⟩)).mpr h)⟩,
    fun ⟨z,a⟩ => ⟨z.val,z.property,fun h => (l _).mp h a⟩⟩

#print axioms two
end LiftTerms
end
end GapStudy.Separation
