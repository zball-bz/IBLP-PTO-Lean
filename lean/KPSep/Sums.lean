import KPSep.Bounded

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


/-! Complementary existential definitions yield separation. Total,
single-valued existential definitions yield the literal range set. -/
namespace KP
variable (M : KP V)
include M

theorem split {P Q : U → Prop} (a : U)
    (e : E1 V {id} P) (k : E1 V {id} Q) (eq : ∀ x, Mem V x a → (P x ↔ ¬Q x)) :
    Separated V a P := by
  obtain ⟨R,d,b⟩ := e
  obtain ⟨S,t,r⟩ := k
  obtain ⟨u,h⟩ := M.collection (d.or t) a (by
    intro x m
    by_cases v : P x
    · obtain ⟨i,p⟩ := (b _).mp v;exact ⟨i,.inl p⟩
    obtain ⟨i,p⟩ := (r x).mp (of_not_not (mt (eq x m).mpr v))
    exact ⟨i,.inr p⟩)
  obtain ⟨y,w⟩ := M.separate a (PacketTower.exists_mem (.const u) d)
  refine ⟨y,fun x => (w _).trans (and_congr_right fun l => ?_)⟩
  constructor
  · rintro ⟨i,_,p⟩;exact (b _).mpr ⟨i,p⟩
  intro p
  obtain ⟨i,v,q⟩ := h _ l
  exact ⟨i,v,q.resolve_right (fun f => (eq _ l).mp p ((r _).mpr ⟨i,f⟩))⟩

end KP

def TotalOn (V : Relation U) (a : U) (P : U → U → Prop) :=
  ∀ x, Mem V x a → ∃ y, P x y

def SingleOn (V : Relation U) (a : U) (P : U → U → Prop) :=
  ∀ ⦃x⦄, Mem V x a → ∀ ⦃y z⦄, P x y → P x z → y=z

def ImageOf (V : Relation U) (a : U) (P : U → U → Prop) (b : U) :=
  ∀ y, Mem V y b ↔ ∃ x, Mem V x a ∧ P x y

abbrev Binary (V : Relation U) (P : U → U → Prop) :=
  E1 V (up {id} id) (fun z : U × U => P z.1 z.2)

variable {R : U → U → Prop}

theorem Binary.read (e : Binary V R) (f0 : Term Γ f) (g0 : Term Γ g) :
    E1 V Γ (fun x => R (f x) (g x)) :=
  e.comp (add_map (one_map f0) g0)

namespace KP
variable (M : KP V) [Nonempty U]
include M

theorem image (h : Binary V R) (d : TotalOn V a R) (u : SingleOn V a R) :
    ∃ b, ImageOf V a R b := by
  obtain ⟨c,m⟩ := h.collect M a d
  have y : E1 V {id} (fun z => ∃ x, Mem V x a ∧ R x z) :=
    E1.below_some M (.const a) (h.read (.snd _ _) (ident.fst id))
  have n : E1 V {id} (fun z => ∀ x, Mem V x a → ∃ w, R x w ∧ w≠z) := by
    refine E1.below_all M (.const _) (E1.exists' M ?_)
    exact (h.read ((Term.snd _ id).fst id) (.snd _ _)).and M (E1.bounded (by kp_form))
  have p : ∀ z, (∃ x, Mem V x a ∧ R x z) ↔ ¬(∀ x, Mem V x a → ∃ w, R x w ∧ w≠z) := by
    intro z
    constructor
    · rintro ⟨x,v,e⟩ t
      obtain ⟨w,o,l⟩ := t x v
      exact l (u v o e)
    intro f
    by_contra t
    refine f (fun x b => ?_)
    obtain ⟨w,q⟩ := d x b
    exact ⟨w,q,fun l => t ⟨_,b,l ▸ q⟩⟩
  obtain ⟨b,q⟩ := M.split c y n (fun x _ => p x)
  refine ⟨b,fun z => (q _).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨x,l,r⟩
  obtain ⟨w,o,t⟩ := m x l
  exact u l t r ▸ o

#print axioms split
#print axioms image
end KP

end
end GapStudy.Separation
