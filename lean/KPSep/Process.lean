import KPSep.Next

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f f0 f1 f2 f3 f4 : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

variable {g i j k : U}

/-! Iteration with a separate admissibility check. When that
check is negative existential, the path condition will fit a
strict two-block formula. -/

structure Process (V : Relation U) where
  ok : U → Prop
  start : U → Prop
  next : U → U → Prop
  initial : ∃x, ok x ∧ start x
  first : ∀ ⦃x y⦄, ok x → start x → ok y → start y → x=y
  moves : ∀ ⦃x⦄, ok x → ∃ y, ok y ∧ next x y
  unique : ∀ ⦃x y z⦄, ok x → ok y → next x y → ok z → next x z → y=z
  root : E1 V {id} start
  rule : Binary V next
  check : A1 V {id} ok

namespace Process

def Steps (R : Process V) (w n b g : U) :=
  (∀ i, Mem V i w → Upto V n i → ∃ x, Mem V x b ∧ Graph.Entry V g i x) ∧
  (∀ i, Mem V i w → Upto V n i → Zero V i → ∀ x, Mem V x b → Graph.Entry V g i x → R.start x) ∧
  (∀ i, Mem V i w → ∀ j, Mem V j w → Upto V n j → Check.Succ V i j →
     ∀ x, Mem V x b → Graph.Entry V g i x → ∀ y, Mem V y b → Graph.Entry V g j y → R.next x y)

def Checks (R : Process V) (w n b g : U) :=
  ∀ i, Mem V i w → Upto V n i → ∀ x, Mem V x b → Graph.Entry V g i x → R.ok x

def Run (R : Process V) (w n b g : U) := R.Steps w n b g ∧ R.Checks w n b g

def Value (R : Process V) (w n x : U) :=
  ∃ b g, R.Run w n b g ∧ Mem V x b ∧ Graph.Entry V g n x

variable {R : Process V} (M : KP V)

theorem Value.ok (p : R.Value w n x) (h : Mem V n w) : R.ok x := by
  obtain ⟨b,g,⟨_,t⟩,m,e⟩ := p
  exact t _ h (.inr rfl) _ m e

theorem Value.first (p : R.Value w n x) (h : Mem V n w) (z : Zero V n) : R.start x := by
  obtain ⟨b,g,⟨⟨_,t,_⟩,_⟩,m,e⟩ := p
  exact t _ h (.inr rfl) z _ m e

variable [Nonempty U]
include M

theorem value_initial (R : Process V) (l : Head.Omega V w) (z : Zero V n) :
    ∃x, R.Value w n x := by
  obtain ⟨x,a,c⟩ := R.initial
  obtain ⟨u,t,s⟩ := l.1.1
  have h := M.zero_eq s z
  subst u
  let b := M.facts.dbl x x
  have m : Mem V x b := (M.facts.mem x x _).mpr (.inl rfl)
  obtain ⟨g,d⟩ := M.relation w b (R:=fun i y => i=n ∧ y=x) (D1.bounded (by kp_form))
  refine ⟨x,b,g,⟨⟨?_,?_,?_⟩,?_⟩,m,(d _ _).mpr ⟨t,m,rfl,rfl⟩⟩
  · intro i e k
    exact ⟨x,m,(d _ _).mpr ⟨e,m,k.resolve_left (z _),rfl⟩⟩
  · intro i _ _ _ y _ r
    exact ((d _ _).mp r).2.2.2.symm ▸ c
  · intro i _ j _ p v
    have e := p.resolve_left (z _)
    exact (z i (e ▸ (v i).mpr (.inr rfl))).elim
  intro i _ _ y _ r
  exact ((d _ _).mp r).2.2.2.symm ▸ a

#print axioms value_initial
end Process

end
end GapStudy.Separation
