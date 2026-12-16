import KPLevels.Hull

/-! Keep the natural object explicit. It follows from KP, and
the tag and graph facts needed for the given history calculus
require no outer counting assumption. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

structure Core (V : Relation U) where
  kp : KP V
  omega : U
  least : Head.Omega V omega

namespace KP
theorem with_omega (M : KP V) [Nonempty U] : Nonempty (Core V) := by
  obtain ⟨w,h⟩ := M.omega_exists
  exact ⟨M,w,h⟩
end KP

namespace Core
variable (M : Core V)
include M

theorem ext (x y : U) (e : ∀ z, Mem V z x ↔ Mem V z y) : x=y :=
  M.kp.facts.ext x y e

theorem same_pair {v : U} (p : Graph.Pair V u x y) (t : Graph.Pair V v x y) : u=v :=
  (M.kp.facts.pair_eq p).trans (M.kp.facts.pair_eq t).symm

theorem tag (k : ℕ) {x : U} (l : Check.NatAt V k x) : Mem V x M.omega := by
  induction k generalizing x with
  | zero =>
    obtain ⟨z,m,h⟩ := M.least.1.1
    have e := M.ext z x fun y => iff_of_false (h _) (l _)
    exact e ▸ m
  | succ k ih =>
    obtain ⟨z,v,h⟩ := l
    obtain ⟨q,j,w⟩ := M.least.1.2 _ (ih v)
    exact M.ext q x (fun y => (w y).trans (h y).symm) ▸ j

theorem different_tags {k j : ℕ} {x : U} (l : Check.NatAt V k x)
    (u : Check.NatAt V j x) : k=j := by
  induction k generalizing x j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      obtain ⟨q,_,e⟩ := u
      exact (l _ ((e _).mpr (.inr rfl))).elim
  | succ k ih =>
    obtain ⟨p,v,h⟩ := l
    cases j with
    | zero => exact (u _ ((h _).mpr (.inr rfl))).elim
    | succ j =>
      obtain ⟨q,a,b⟩ := u
      have e : p=q := by
        by_contra no
        have t := ((b p).mp ((h p).mpr (.inr rfl))).resolve_right no
        have z := ((h q).mp ((b q).mpr (.inr rfl))).resolve_right (Ne.symm no)
        exact M.kp.asymmetric t z
      subst q
      exact congrArg Nat.succ (ih v a)

theorem same_length (a : Graph.OnDomain V x y) (b : Graph.OnDomain V x z) : y=z :=
  M.ext y z fun i =>
    ⟨fun e => b.domain (a.2 i e).choose_spec.1,fun e => a.domain (b.2 i e).choose_spec.1⟩

theorem append_length {v : U} (s : Val.Append V v x w)
    (a : Graph.OnDomain V v n) (b : Graph.OnDomain V w m) : Check.Succ V n m := by
  obtain ⟨p,_,k,⟨u,l,h⟩,e⟩ := s
  obtain rfl := M.same_length a k
  intro z
  constructor
  · intro s
    obtain ⟨y,⟨t,j,r⟩,_⟩ := b.2 z s
    rcases (e _).mp j with t|t
    · exact .inl (a.domain ⟨_,t,r⟩)
    exact .inr (r.injective t).1
  rintro (v|rfl)
  · obtain ⟨y,⟨t,j,r⟩,_⟩ := a.2 z v
    exact b.domain ⟨t,(e _).mpr (.inl j),r⟩
  exact b.domain ⟨_,l,h⟩

theorem shape [Nonempty U] (m : Mem V n M.omega) :
    Val.Empty V n ∨ ∃ p, Mem V p n ∧ Check.Succ V p n := ((M.kp.omega_iff M.least _).mp m).2.1

theorem ord [Nonempty U] : Head.Ord V M.omega := M.kp.omega_ord M.least
end Core
#print axioms Core.different_tags
#print axioms Core.append_length
end
end GapStudy.Separation
