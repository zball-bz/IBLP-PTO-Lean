import ZThree.MeetWitness

/-! A compositional language for constant-domain forcing. The
ambient relation and its ordinary reading on a counted hull are
carried together. Success for finitely many formulas is simultaneous,
by intersection of their requirements.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {X : Type} {τ : Input D X} {P a t p μ : Obj D}
    {F G : X → Obj D → Prop} {E H : Obj D → X → Obj D → Prop}

def SettlesOn (P : Obj D) (τ : Input D X) (F : X → Obj D → Prop)
    (E : Obj D → X → Obj D → Prop) (t p : Obj D) :=
  ∀ x, WithinSet t τ x → Settles P (F x) (E t x) p

structure Assertion (W : Scope D) (a μ P : Obj D) (τ : Input D X)
    (F : X → Obj D → Prop) (E : Obj D → X → Obj D → Prop) : Prop where
  test : Plain W (extra τ) (fun w => F w.1 w.2)
  stable : ∀ x, WithinSet a τ x → Regular P (F x)
  ready : Achievable W a μ P (SettlesOn P τ F E)

namespace Assertion

theorem atom (s : Setting W a μ) (u : W.has P) (v : Sub P a) (k : Track W a τ)
    (l : Plain W (extra τ) (fun w => F w.1 w.2))
    (h : ∀ x, WithinSet a τ x → Regular P (F x)) :
    Assertion W a μ P τ F (fun _ => F) := by
  refine ⟨l,h,(decide s u v k l (fun _ w => (h _ w).keep)).weaken ?_⟩
  intro t _ d p _ b x m
  obtain ⟨q,_,g,j,r⟩ := b x m
  exact (Settles.atom (h x (m.up d)).keep g r).up j

theorem constant (s : Setting W a μ) {G : X → Prop}
    (l : Plain W τ G) (P : Obj D) :
    Assertion W a μ P τ (fun x _ => G x) (fun _ x _ => G x) :=
  ⟨l.comp (.fst _ _),fun _ _ => const_regular _ _,
    ((Demand.trivial s).toGoal P).weaken fun _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem and (s : Setting W a μ)
    (p : Assertion W a μ P τ F E) (q : Assertion W a μ P τ G H) :
    Assertion W a μ P τ (fun x v => F x v ∧ G x v) (fun t x v => E t x v ∧ H t x v) :=
  ⟨p.test.and q.test,fun _ h => (p.stable _ h).conj (q.stable _ h),
    (p.ready.and s q.ready).weaken fun _ _ _ _ _ h _ m => (h.1 _ m).and (h.2 _ m)⟩

theorem neg (u : W.has P) (p : Assertion W a μ P τ F E) :
    Assertion W a μ P τ (fun x => Deny P (F x)) (fun t x v => ¬E t x v) :=
  ⟨plain_deny u p.test,fun _ h => (p.stable _ h).complement,
    p.ready.weaken fun _ _ _ _ _ h _ m => (h _ m).neg⟩

theorem ex {F : X × Obj D → Obj D → Prop} {E : Obj D → X × Obj D → Obj D → Prop}
    (s : Setting W a μ) (u : W.has P) (v : Sub P a) (k : Track W a τ)
    (p : Assertion W a μ P (extra τ) F E) :
    Assertion W a μ P τ (fun x => Positive P (ExistsOver a F x))
      (fun t => ExistsOver t (E t)) := by
  have d := witness_hit s u v k p.test p.stable
  exact ⟨plain_positive u (exists_over s p.test),fun _ _ => Positive.regular _ _,
    (d.and s p.ready).weaken fun _ _ e _ _ w => exists_settles e w.1 w.2⟩

end Assertion
#print axioms Assertion.atom
#print axioms Assertion.ex
end GapStudy.ThreeSort.Local.Obj
