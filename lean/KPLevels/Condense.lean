import KPLevels.Collapse

/-! A collapse of the chosen hull preserves the fixed history test.
The two models need not share all their elements. Membership on
the small source is interpreted by the induced substructure. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse

namespace Collapse
variable (K : Collapse V d b f)
include K

theorem safe (e : Elementary V c d) : SafeHull V b := by
  refine ⟨K.trans,?_,?_⟩
  · intro x m
    obtain ⟨s,t⟩ := (K.onto x).mp m
    obtain ⟨j,j0,k⟩ := e.sum _ (K.dom t)
    obtain ⟨u,v⟩ := (K.domain j).mp j0
    refine ⟨u,K.val v,?_,?_⟩
    · intro y n z z0
      obtain ⟨y',_,p,q⟩ := (K.shows t).2 _ n
      obtain ⟨z',_,p',q'⟩ := (K.shows q).2 _ z0
      exact K.push q' v (k.1 _ p _ p')
    intro y n
    obtain ⟨y',r,p,q⟩ := (K.shows v).2 _ n
    obtain ⟨z,l,a,h⟩ := e.middle _ (K.dom t) _ r (k.2 _ p)
    obtain ⟨o,w⟩ := (K.domain z).mp l
    exact ⟨o,K.push w t a,K.push q w h⟩
  intro x m y n
  obtain ⟨r,p⟩ := (K.onto x).mp m
  obtain ⟨s,q⟩ := (K.onto y).mp n
  obtain ⟨t,h,u⟩ := e.double _ (K.dom p) _ (K.dom q)
  obtain ⟨z,l⟩ := (K.domain t).mp h
  refine ⟨z,K.val l,fun a => ?_⟩
  constructor
  · intro v
    obtain ⟨i,_,j,k⟩ := (K.shows l).2 _ v
    rcases (u _).mp j with rfl|rfl
    · exact .inl (K.single k p)
    exact .inr (K.single k q)
  rintro (rfl|rfl)
  · exact K.push p l ((u _).mpr (.inl rfl))
  exact K.push q l ((u _).mpr (.inr rfl))

def Correspond (V : Relation U) (f : U) (σ : ℕ → Inside V d) (τ : ℕ → Inside V b) :=
  ∀ i, Graph.Entry V f (σ i).val (τ i).val

variable {σ : ℕ → Inside V d} {τ : ℕ → Inside V b}
omit K in
theorem Correspond.update_iff (h : Correspond V f σ τ) (i : ℕ) (x : Inside V d)
    (y : Inside V b) (e : Graph.Entry V f x.val y.val) :
    Correspond V f (update σ i x) (update τ i y) := by
  intro j
  by_cases l : j=i
  · subst j;simp only [update_self];exact e
  simp only [update_of_ne l];exact h j

theorem transfer_ex (i : ℕ) {q : Formula} (h : Correspond V f σ τ)
    (ih : ∀ {σ τ}, Correspond (d:=d) (b:=b) V f σ τ →
      (EdgeCode.Sat (inner V d) q σ ↔ EdgeCode.Sat (inner V b) q τ)) :
    EdgeCode.Sat (inner V d) (.ex i q) σ ↔ EdgeCode.Sat (inner V b) (.ex i q) τ := by
  constructor
  · rintro ⟨x,m⟩
    obtain ⟨y,q⟩ := (K.domain _).mp x.property
    exact ⟨⟨y,K.val q⟩,(ih (h.update_iff i x ⟨y,K.val q⟩ q)).mp m⟩
  rintro ⟨y,m⟩
  obtain ⟨x,q⟩ := (K.onto _).mp y.property
  exact ⟨⟨x,K.dom q⟩,(ih (h.update_iff i ⟨x,K.dom q⟩ y q)).mpr m⟩

theorem transfer (M : KP V) [Nonempty U] (e : Elementary V c d)
    {q : Formula} (m : Matrix false q) (h : Correspond V f σ τ) :
    EdgeCode.Sat (inner V d) q σ ↔ EdgeCode.Sat (inner V b) q τ := by
  induction m generalizing σ τ with
  | eq i j =>
    change σ i = σ j ↔ τ i = τ j
    constructor
    · intro k
      have l := h i
      rw [k] at l
      exact Subtype.ext (K.single l (h j))
    intro k
    have l := h i
    rw [k] at l
    exact Subtype.ext (K.injective M e.ext l (h j))
  | mem i j => exact K.iff_mem M e.ext (h i) (h j)
  | neg _ ih => exact not_congr (ih h)
  | both _ _ ih jh => exact and_congr (ih h) (jh h)
  | exists' i _ _ ih => exact K.transfer_ex i h (fun h => ih h)
  | bd i j _ _ ih =>
    apply K.transfer_ex (q:=(bel i j).and _) i h
    intro σ τ r
    exact and_congr (K.iff_mem M e.ext (r i) (r j)) (ih r)

#print axioms safe
#print axioms transfer
end Collapse
end
end GapStudy.Separation
