import KPSep.Naturals
import OneYTruth.Gap.HistoryRoom

/-! The auxiliary domains are transient sets closed under
unordered pairing and unions. No powerset or additional head
structure occurs in the assumptions. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

def KDouble (V : Relation U) (z x y : U) := Graph.Double V z x y

theorem check_KDouble [Nonempty U] (u : Term Γ f) (v : Term Γ g) (w : Term Γ h) :
    Def V Γ (fun z => KDouble V (f z) (g z) (h z)) := by
  have d : Def V Γ (fun z => Mem V (g z) (f z) ∧ Mem V (h z) (f z) ∧
      ∀ a, Mem V a (f z) → a=g z ∨ a=h z) := by kp_form
  refine d.congr ?_
  intro z
  exact ⟨fun ⟨b,c,d⟩ x => ⟨d x,by rintro (rfl|rfl) <;> assumption⟩,
    fun p => ⟨(p _).mpr (.inl rfl),(p _).mpr (.inr rfl),fun _ => (p _).mp⟩⟩

def SafeHull (V : Relation U) (a : U) :=
  Head.Trans V a ∧
  (∀ x, Mem V x a → ∃ u, Mem V u a ∧ SumOf V x u) ∧
  (∀ x, Mem V x a → ∀ y, Mem V y a → ∃ z, Mem V z a ∧ KDouble V z x y)

def Widen (V : Relation U) (a b : U) :=
  Sub V a b ∧
  (∀ x, Mem V x a → Sub V x b) ∧
  (∀ x, Mem V x a → ∃ u, Mem V u b ∧ SumOf V x u) ∧
  (∀ x, Mem V x a → ∀ y, Mem V y a → ∃ z, Mem V z b ∧ KDouble V z x y) ∧
  (∀ z, Mem V z b → Mem V z a ∨ (∃ x, Mem V x a ∧ Mem V z x) ∨
    (∃ x, Mem V x a ∧ SumOf V x z) ∨
    ∃ x, Mem V x a ∧ ∃ y, Mem V y a ∧ KDouble V z x y)

theorem check_SafeHull [Nonempty U] (u : Term Γ f) :
    Def V Γ (fun z => SafeHull V (f z)) := by unfold SafeHull;kp_form

theorem check_Widen [Nonempty U] (u : Term Γ f) (v : Term Γ g) :
    Def V Γ (fun z => Widen V (f z) (g z)) := by unfold Widen;kp_form

namespace KP
variable (M : KP V)

theorem sum_iff (h : SumOf V a b) (z : U) :
    Mem V z b ↔ ∃ y, Mem V y a ∧ Mem V z y :=
  ⟨h.2 z,fun ⟨_,d,t⟩ => h.1 _ d _ t⟩

theorem pair_union {P : U}
    (p : Graph.Pair V P x y) (e : SumOf V P z) : KDouble V z x y :=
  fun t => (sum_iff e t).trans p.coords

include M
theorem sum_eq (h : SumOf V a b) (k : SumOf V a c) : b=c :=
  M.facts.ext _ _ fun x => (sum_iff h x).trans (sum_iff k x).symm

theorem double_eq (u : KDouble V b x y) (v : KDouble V c x y) : b=c :=
  M.facts.ext _ _ fun t => (u t).trans (v t).symm

theorem get_sum (a : U) : ∃ b, SumOf V a b := by
  obtain ⟨b,e⟩ := M.union a
  exact ⟨b,fun x h z l => (e z).mpr ⟨x,h,l⟩,fun z => (e z).mp⟩

theorem sums [Nonempty U] (a : U) : ∃ b, ImageOf V a (SumOf V) b :=
  M.image (E1.bounded (check_SumOf (ident.fst _) (.snd _ _))) (fun x _ => M.get_sum x)
    (fun _ _ _ _ => M.sum_eq)

theorem doubles [Nonempty U] (a : U) :
    ∃ b, ∀ z, Mem V z b ↔ ∃ x, Mem V x a ∧ ∃ y, Mem V y a ∧ KDouble V z x y := by
  obtain ⟨p,l⟩ := M.product a a
  obtain ⟨b,u⟩ := M.sums p
  refine ⟨b,fun z => (u z).trans ?_⟩
  constructor
  · rintro ⟨t,m,h⟩
    obtain ⟨x,e,y,d,q⟩ := (l t).mp m
    exact ⟨x,e,y,d,pair_union q h⟩
  rintro ⟨x,m,y,n,h⟩
  have k := M.facts.pair_spec x y
  obtain ⟨u,j⟩ := M.get_sum (M.facts.pair x y)
  exact ⟨_,(l _).mpr ⟨x,m,y,n,k⟩,M.double_eq (pair_union k j) h ▸ j⟩

end KP

#print axioms KP.doubles

namespace KP
variable (M : KP V)
include M

theorem widen [Nonempty U] (a : U) : ∃ b, Widen V a b := by
  obtain ⟨u,k⟩ := M.union a
  obtain ⟨s,e⟩ := M.sums a
  obtain ⟨d,t⟩ := M.doubles a
  obtain ⟨v,r⟩ := M.merge s d
  obtain ⟨z,f⟩ := M.merge u v
  obtain ⟨b,g⟩ := M.merge a z
  have iff (x) : Mem V x b ↔ Mem V x a ∨ (∃ y, Mem V y a ∧ Mem V x y) ∨
      (∃ y, Mem V y a ∧ SumOf V y x) ∨
      ∃ y, Mem V y a ∧ ∃ z, Mem V z a ∧ KDouble V x y z := by
    rw [g,f,r,k,e,t]
  refine ⟨b,fun x m => (iff x).mpr (.inl m),fun x m y h => (iff y).mpr
    (.inr (.inl ⟨x,m,h⟩)),?_,?_,fun x => (iff x).mp⟩
  · intro x m
    obtain ⟨y,v⟩ := M.get_sum x
    exact ⟨_,(iff _).mpr (.inr (.inr (.inl ⟨_,m,v⟩))),v⟩
  intro x m y h
  obtain ⟨z,t⟩ := M.facts.double x y
  exact ⟨_,(iff _).mpr (.inr (.inr (.inr ⟨_,m,_,h,t⟩))),t⟩

theorem widen_sub (h : Widen V a b) (k : Widen V a c) : Sub V b c := by
  intro x l
  rcases h.2.2.2.2 x l with y|⟨u,d,g⟩|⟨u,d,g⟩|⟨u,d,v,r,g⟩
  · exact k.1 x y
  · exact k.2.1 _ d _ g
  · obtain ⟨z,e,t⟩ := k.2.2.1 u d
    exact M.sum_eq t g ▸ e
  obtain ⟨z,e,t⟩ := k.2.2.2.1 u d v r
  exact M.double_eq t g ▸ e

theorem widen_unique (h : Widen V a b) (k : Widen V a c) : b=c :=
  M.facts.ext _ _ fun z => ⟨M.widen_sub h k z,M.widen_sub k h z⟩

end KP

namespace SafeHull
variable (d0 : SafeHull V a)
include d0

theorem join (l : Mem V x a) (r : Mem V y a) :
    ∃ z, Mem V z a ∧ ∀ u, Mem V u z ↔ Mem V u x ∨ Mem V u y := by
  obtain ⟨p,m,h⟩ := d0.2.2 x l y r
  obtain ⟨z,v,e⟩ := d0.2.1 _ m
  refine ⟨z,v,fun u => (KP.sum_iff e u).trans ?_⟩
  exact ⟨by rintro ⟨_,k,t⟩; rcases (h _).mp k with rfl|rfl <;> tauto,
    fun g => g.elim (fun s => ⟨x,(h _).mpr (.inl rfl),s⟩) (fun s => ⟨y,(h _).mpr (.inr rfl),s⟩)⟩

theorem closed : Levels.History.Closed V a := by
  constructor
  · intro x y l r
    obtain ⟨s,h,k⟩ := d0.2.2 x l x l
    obtain ⟨u,g,t⟩ := d0.2.2 x l y r
    obtain ⟨z,m,q⟩ := d0.2.2 _ h _ g
    exact ⟨z,m,s,u,k,t,q⟩
  intro x y l r
  obtain ⟨s,h,k⟩ := d0.2.2 y r y r
  obtain ⟨z,e,v⟩ := d0.join l h
  exact ⟨z,e,fun u => (v u).trans (or_congr Iff.rfl ((k u).trans or_self_iff))⟩
end SafeHull

#print axioms KP.widen_unique
#print axioms SafeHull.closed
end
end GapStudy.Separation
