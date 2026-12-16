import StrongUpper.Composition

/-! One old transitive level for any finite collection of
ambient bounded Skolem requests. It contains all numbers and
is closed under ordered pairs. -/
namespace GapStudy.GapNext.StrongUpper
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open scoped Classical
noncomputable section
variable {B : Scene} {m n : ℕ}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
open Language
open Inner (Unary Relation)
open _root_.GapStudy.GapNext.StrongUpper.Clock (Stage mark slot)
variable {x y z : Y→B.O} {i j : Fin m} {a b c t u v w : B.O} {π : Z→Y}

structure Hull (B : Scene) (c : B.O) : Prop where
  omega : Mem B.rel B.ω c
  down : ∀ a x, Mem B.rel a c → Mem B.rel x a → Mem B.rel x c
  pair : ∀ x y, Mem B.rel x c → Mem B.rel y c → Mem B.rel (box x y) c

theorem Hull.tags (h : Hull B c) (i : B.N) : Mem B.rel (B.number i) c :=
  h.down _ _ h.omega (NatPlus.mem B.H _)

theorem Hull.first {x y : B.O} (h : Hull B c) (m : Mem B.rel (box x y) c) : Mem B.rel x c := by
  obtain ⟨u,l,k⟩ := (box_spec x y).coords.mpr (.inl (rfl : x=x))
  exact h.down _ _ (h.down _ _ m l) k

structure Need (B : Scene) where
  test : B.U→B.U→Prop
  proof : HeadClock.Small₂ B.V test

def Meets (c : B.O) (d : Need B) :=
  ∀ x, Mem B.V x c.val → (∃ y, Mem B.V y B.H.carrier ∧ d.test x y) →
    ∃ y, Mem B.V y c.val ∧ d.test x y

def Often (B : Scene) (P : B.O→Prop) :=
  ∃ l : List (Need B), ∀ c, Hull B c → (∀ d ∈ l, Meets c d) → P c

namespace Often
variable {P Q : B.O→Prop}

theorem always (t : ∀ c, Hull B c → P c) : Often B P := ⟨[],fun _ e _ => t _ e⟩

theorem weaken (p : Often B P) (e : ∀ c, Hull B c → P c → Q c) : Often B Q := by
  obtain ⟨l,v⟩ := p
  exact ⟨l,fun c h a => e c h (v c h a)⟩

theorem and (p : Often B P) (q : Often B Q) : Often B (fun c => P c ∧ Q c) := by
  obtain ⟨l,v⟩ := p
  obtain ⟨r,w⟩ := q
  exact ⟨l++r,fun c h a => ⟨v c h (fun d u => a _ (List.mem_append_left _ u)),
    w c h (fun d u => a _ (List.mem_append_right _ u))⟩⟩

theorem one (d : Need B) : Often B (fun c => Meets c d) :=
  ⟨[d],fun _ _ t => t _ (List.mem_singleton_self _)⟩

theorem every {P : Fin m→B.O→Prop} (h : ∀ i, Often B (P i)) :
    Often B (fun c => ∀ i, P i c) := by
  suffices f : ∀ l : List (Fin m), Often B (fun c => ∀ i ∈ l, P i c) from
    (f (List.finRange m)).weaken fun _ _ x i => x _ (List.mem_finRange i)
  intro l
  induction l with
  | nil => exact always fun _ _ i e => (List.not_mem_nil e).elim
  | cons i l ih =>
    exact ((h i).and ih).weaken fun _ _ e j a => (List.mem_cons.mp a).elim
      (fun l => l.symm ▸ e.1) (e.2 _)

theorem use (a : Often B P) : ∃ c, Hull B c ∧ P c := by
  obtain ⟨l,v⟩ := a
  let F := fun i : Fin l.length => (l.get i).test
  obtain ⟨δ,u,_,_,ne,lim,old,o,tr,⟨g,run⟩,f⟩ := RealGap.Skolem.closure
    (F:=F) B.M (fun i => (l.get i).proof)
    (Canonical.omega_below B.H) ((B.H.old _).mp B.H.shared)
  let c : B.O := ⟨u,(B.H.old _).mpr old⟩
  have h : Hull B c := by
    refine ⟨o,fun _ _ m n => tr _ m _ n,?_⟩
    intro x y t r
    obtain ⟨z,p,q⟩ := (RealGap.Skolem.limit_closed B.H run ne lim).pair _ _ t r
    let d : B.O := ⟨z,B.H.closed c.property p⟩
    have j := Image.pair_unique B.H.model ((Image.pair_part B.H d x y).mpr q) (box_spec x y)
    rw [←j];exact p
  refine ⟨c,h,v c h ?_⟩
  intro d g
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp g
  exact f i
end Often

#print axioms Often.use
end
end GapStudy.GapNext.StrongUpper
