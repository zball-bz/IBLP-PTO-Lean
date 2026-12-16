import KPLevels.Language

/-! A literal first-order theory in the upstream proof calculus.
K is KP with infinity, full formula induction and a first uncountable
ordinal. KL additionally assumes V=L. Marked is its conservative
presentation naming the actual L at the first uncountable ordinal. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open OneY.PairPTO OneY.PairPTO.ACA Formula

namespace Schema
variable {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop} {p : Formula}

def uncountable : Formula := .ex 0 (.ex 3 (.and natural initial))
def K : Set Formula := {p | Base p ∨ p=uncountable}
def KL : Set Formula := insert (constructible Truth.checks) K
def Marked : Set Formula := insert marker (insert (constructible Truth.checks) {p | Base p})

def HasOmegaOne (V : Relation U) := ∃w a, Head.Omega V w ∧ FirstUncountable V a w
def Models (V : Relation U) (T : Set Formula) := ∀p ∈ T, Valid V (fun _ => True) p

theorem raw_real : uncountable.Real V D σ ζ ↔
    ∃ a w, Head.Omega V w ∧ LeastUncountable V a w := by
  simp (disch:=decide) only [uncountable,Real,natural_real,initial_real,update_self,update_of_ne]

theorem k_first (h : p ∈ K) : p.firstOrder := by
  rcases h with b|rfl
  · exact b.pure
  have f (j) : (countable j).firstOrder := by
    simp [countable,Index.zero,alt,firstOrder,bel,Formula.all,surj_first]
  simp [uncountable,natural,initial,inductiveSet,bounded,iffF,alt,firstOrder,Formula.all,
    Formula.imp,bel,Index.ordinal_first,f]

theorem kl_first (h : p ∈ KL) : p.firstOrder := by
  rcases h with rfl|h
  · exact constructible_first _
  exact k_first h

theorem marked_first (h : p ∈ Marked) : p.firstOrder := by
  rcases h with rfl|rfl|h
  · exact marker_first
  · exact constructible_first _
  exact Base.pure h

variable [Nonempty U]

theorem k_models : Models V K ↔ KP V ∧ HasOmegaOne V := by
  constructor
  · intro h
    have M : KP V := base_iff.mp fun _ m => h _ (.inl m)
    obtain ⟨a,w,n,q⟩ := raw_real.mp (h _ (.inr rfl) (fun _ => Classical.arbitrary U)
      (fun _ _ => False) (fun _ => trivial))
    exact ⟨M,w,a,n,(M.w1_iff n _).mp q⟩
  rintro ⟨M,w,a,n,q⟩ p (b|rfl)
  · exact base_iff.mpr M _ b
  exact fun _ _ _ => raw_real.mpr ⟨a,w,n,(M.w1_iff n _).mpr q⟩

theorem kl_models : Models V KL ↔ KP V ∧ Constructible Truth.checks V ∧ HasOmegaOne V := by
  constructor
  · intro h
    obtain ⟨M,k⟩ := k_models.mp fun _ e => h _ (.inr e)
    exact ⟨M,(constructible_real _).mp (h _ (.inl rfl) (fun _ => Classical.arbitrary U)
      (fun _ _ => False) (fun _ => trivial)),k⟩
  rintro ⟨M,l,k⟩ p (rfl|e)
  · exact fun _ _ _ => (constructible_real _).mpr l
  exact k_models.mpr ⟨M,k⟩ _ e

theorem marked_models : Models V Marked ↔ KP V ∧ Constructible Truth.checks V ∧
    ∃ w a z, Head.Omega V w ∧ FirstUncountable V a w ∧ RealLevel V a z ∧ Tagged V w a z := by
  constructor
  · intro h
    have M : KP V := base_iff.mp fun _ e => h _ (.inr (.inr e))
    have l := (constructible_real _).mp (h _ (.inr (.inl rfl)) (fun _ => Classical.arbitrary U)
      (fun _ _ => False) (fun _ => trivial))
    obtain ⟨a,g,z,w,t,n,q,r⟩ := marker_real.mp
      (h _ (.inl rfl) (fun _ => Classical.arbitrary U) (fun _ _ => False) (fun _ => trivial))
    exact ⟨M,l,w,a,z,n,(M.w1_iff n _).mp q,⟨g,r⟩,t⟩
  rintro ⟨M,l,w,a,z,n,q,⟨g,e⟩,r⟩ p (rfl|rfl|h)
  · exact fun _ _ _ => marker_real.mpr ⟨a,g,z,w,r,n,(M.w1_iff n _).mpr q,e⟩
  · exact fun _ _ _ => (constructible_real _).mpr l
  exact base_iff.mpr M _ h

theorem expand (h : Models V KL) :
    ∃ W : Relation U, Mem V=Mem W ∧ Models W Marked := by
  obtain ⟨M,l,w,a,n,q⟩ := kl_models.mp h
  obtain ⟨z,e⟩ := M.realLevel_exists l q.1
  exact ⟨nameHead V w a z,rfl,marked_models.mpr ⟨M.retag w a z,tag_constructible l w a z,
    w,a,z,n,q,e,Tagged.self V w a z⟩⟩

theorem forget (h : Models V Marked) : Models V KL := by
  obtain ⟨M,l,w,a,_,n,q,_⟩ := marked_models.mp h
  exact kl_models.mpr ⟨M,l,w,a,n,q⟩

theorem blocks (h : Models V Marked) (k : ℕ) : Models V (Bare.plus (k+1)) := by
  obtain ⟨M,l,w,a,z,n,q,e,t⟩ := marked_models.mp h
  rw [t.reduces]
  exact M.bare_blocks l n q e k

#print axioms k_models
#print axioms expand
#print axioms blocks
end Schema
end
end GapStudy.Separation
