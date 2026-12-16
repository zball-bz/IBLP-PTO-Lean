import ZThree.OpenPredicates

/-!
A class of internally well-ordered extensional structures. "Valid"
has the allowed quantifier complexity for the domain of the
stage-induction: the order test is the low no-stream formula.
-/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M}
    {X Y Z : Type} {Γ : Ctx M X} {Δ : Ctx M Y} {π : Y → X}

structure View (M : Model) where
  has : M.R → Prop
  mem : M.R → M.R → Prop
  lt : M.R → M.R → Prop

namespace View
variable {S V W : View M} {A : X → View M} {x y z : M.R}

structure Visible (Γ : Ctx M X) (A : X → View M) : Prop where
  has : One Γ (fun x => (A x).has)
  mem : Two Γ (fun x => (A x).mem)
  lt : Two Γ (fun x => (A x).lt)

theorem Visible.comp (h : Visible Γ A) (m : Map Δ Γ π) : Visible Δ (A ∘ π) :=
  ⟨h.has.comp m,h.mem.comp m,h.lt.comp m⟩

structure Defined (S : View M) : Prop where
  has : Unary (M:=M) S.has
  mem : Binary (M:=M) S.mem
  lt : Binary (M:=M) S.lt

theorem Visible.atIndex (h : Visible Γ A) (x : X) : Defined (A x) :=
  ⟨h.has.atIndex x,h.mem.atIndex x,h.lt.atIndex x⟩

theorem Defined.const (h : Defined S) (Γ : Ctx M X) : Visible Γ (fun _ => S) :=
  ⟨One.fixed h.has,Two.fixed h.mem,Two.fixed h.lt⟩

structure Good (B : Alphabet M) (S : View M) : Prop where
  support : ∀ a, S.has a → B.C a
  bound : ∀ a b, S.mem a b → S.has a ∧ S.has b ∧ S.lt a b
  restricted : ∀ a b, S.lt a b → S.has a ∧ S.has b
  ext : ∀ x y, S.has x → S.has y → (∀ z, S.mem z x ↔ S.mem z y) → x=y
  linear : Linear M S.has S.lt
  wf : InternalWF M S.has S.lt

theorem good_def (B : Alphabet M) (h : Visible Γ A) :
    Simple Γ (fun x => Good B (A x)) := by
  have s : Simple Γ (fun x => ∀ i, (A x).has i → B.C i) := by
    refine allR ?_
    intro Y Δ π m i t
    exact (h.has.test m t).imp (B.c_def t)
  have b : Simple Γ (fun x => ∀ i j, (A x).mem i j →
      (A x).has i ∧ (A x).has j ∧ (A x).lt i j) := by
    refine allR ?_
    intro Y Δ π m i t
    refine allR ?_
    intro Z Θ ρ n j u
    let e := m.trans n
    have a := n.real t
    exact (h.mem.test e a u).imp
      ((h.has.test e a).and ((h.has.test e u).and (h.lt.test e a u)))
  have r : Simple Γ (fun x => ∀ i j, (A x).lt i j → (A x).has i ∧ (A x).has j) := by
    refine allR ?_
    intro Y Δ π m i t
    refine allR ?_
    intro Z Θ ρ n j u
    let e := m.trans n
    have a := n.real t
    exact (h.lt.test e a u).imp ((h.has.test e a).and (h.has.test e u))
  have u : Simple Γ (fun x => ∀ i j, (A x).has i → (A x).has j →
      (∀ z, (A x).mem z i ↔ (A x).mem z j) → i=j) := by
    refine allR ?_
    intro Y Δ π m i t
    refine allR ?_
    intro Z Θ ρ n j v
    let e := m.trans n
    have a := n.real t
    refine (h.has.test e a).imp ((h.has.test e v).imp
      (Simple.imp (allR ?_) (Simple.eqR a v)))
    intro T Λ σ l z k
    exact (h.mem.test (e.trans l) k (l.real a)).iff (h.mem.test (e.trans l) k (l.real v))
  have l := linear_test h.has h.lt
  have d := no_descent B h.has h.lt
  refine (s.and (b.and (r.and (u.and (l.and d))))).congr ?_
  intro x
  constructor
  · rintro ⟨s,b,r,u,l,d⟩
    exact ⟨s,b,r,u,l,(B.criterion (h.has.atIndex x) (h.lt.atIndex x) s).mp d⟩
  exact fun g => ⟨g.support,g.bound,g.restricted,g.ext,g.linear,g.wf.no_stream B⟩

/-- End-extension for both membership and the canonical ordering. -/
structure Initial (S V : View M) : Prop where
  has : ∀ x, S.has x → V.has x
  mem : ∀ x y, S.has y → (S.mem x y ↔ V.mem x y)
  lt : ∀ x y, S.has y → (S.lt x y ↔ V.lt x y)

theorem Initial.refl (S : View M) : Initial S S :=
  ⟨fun _ => id,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

theorem Initial.trans (h : Initial S V) (u : Initial V W) : Initial S W :=
  ⟨fun x d => u.has x (h.has x d),
   fun x y d => (h.mem x y d).trans (u.mem x y (h.has y d)),
   fun x y d => (h.lt x y d).trans (u.lt x y (h.has y d))⟩

theorem Good.extensional (g : Good B S) (x y : M.R) (p : S.has x) (q : S.has y) :
    x=y ↔ ∀ z, S.mem z x ↔ S.mem z y :=
  ⟨fun e z => by rw [e],g.ext x y p q⟩

theorem Good.mem_induction (g : Good B S) {P : M.R → Prop} (p : Simple (realCtx M) P)
    (step : ∀ x, S.has x → (∀ z, S.mem z x → P z) → P x) : ∀ x, S.has x → P x :=
  g.wf.simple B.low p fun x a h => step x a fun z m => h z (g.bound z x m).1 (g.bound z x m).2.2

#print axioms good_def
#print axioms Good.mem_induction
end View
end GapStudy.ThreeSort.Local
