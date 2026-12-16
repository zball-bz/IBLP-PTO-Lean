import Refutation.Comprehension
import Refutation.Reduction
import Refutation.Low

/-! This is the upper-bound proof obligation left by pure logic. The order
can retain the domain and relation indices appearing in the original proof. -/
namespace GapStudy.Refutation.Worlds
open ThreeSort ThreeSort.Arithmetic ThreeSort.Arithmetic.Primitive
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {S : Site} (M : Worlds S) {w : S.W} {q : Presented}

def Induction :=
  ∀ ⦃w⦄ (X : M.R.D w),
    (∀ ⦃v⦄ (f : S.Hom w v) (z : M.N.D v), (M.pred Raw.zeroIndex).app z z →
      M.lower.app z (M.R.map f X)) →
    (∀ ⦃v⦄ (f : S.Hom w v) (x y : M.N.D v), (M.pred Raw.succIndex).app x y →
      M.lower.app x (M.R.map f X) → M.lower.app y (M.R.map f X)) →
    ∀ x, M.lower.app x X

def Natural := ∀ p, Numerical p → ∀ ⦃w⦄ (a : M.Args w), M.low M.upper a p

theorem ordinary_induction (m : M.Induction) (a : M.Args w) :
    M.low M.upper a inductionAx := by
  apply M.low_imp.mpr
  intro v f b u g x
  let d := M.move g (M.move f a)
  have e : M.low M.upper d (.and start advance) := M.low_keep g b
  apply m (d.r 0)
  · intro j h z p
    exact M.low_mp (e.1 h z) p
  intro j h y z p l
  have t := e.2 h y (S.unit j) z
  rw [M.move_unit] at t
  exact M.low_mp (M.low_mp t p) l

theorem validate (n : M.Natural) (i : M.Induction) : ∀ p ∈ core, M.lang.Valid p := by
  rintro _ (rfl|⟨p,h,rfl⟩)
  · exact (M.statement_iff _).mpr (fun _ a => M.ordinary_induction i a)
  exact (M.statement_iff _).mpr (n _ h)

structure Bad (q : Presented) (X : M.R.D w) : Prop where
  some : ∃ x, M.lower.app x X
  domain : ∀ ⦃v⦄ (f : S.Hom w v) (x), M.lower.app x (M.R.map f X) →
    (M.pred (indexOf q.domain_code)).app x x
  falls : ∀ ⦃v⦄ (f : S.Hom w v) (x), M.lower.app x (M.R.map f X) →
    ∃ u, ∃ g : S.Hom v u, ∃ y, M.lower.app y (M.R.map g (M.R.map f X)) ∧
      (M.pred (indexOf q.relation_code)).app y (M.N.map g x)

theorem closed_bad (a : M.Args w) (h : M.Bad q (a.r 0)) :
    M.low M.upper a (closed (indexOf q.domain_code) (indexOf q.relation_code)) := by
  intro v f x
  apply M.low_imp.mpr
  intro u g b
  rw [move_number,← move_comp] at b ⊢
  change M.lower.app _ (M.R.map (S.comp f g) (a.r 0)) at b
  refine ⟨h.domain _ _ b,?_⟩
  intro t j z
  rw [move_number,← move_comp] at z
  have e := M.lower.keep j b
  rw [← Fibre.two] at e
  obtain ⟨s,k,y,c,d⟩ := h.falls _ _ e
  have l := z k y
  rw [move_number] at l
  exact M.low_refute (M.low_mp l c) d

theorem impossible {X : M.R.D w} (h : M.Bad q X) (p : M.lang.Valid (law (prevent q))) : False := by
  obtain ⟨n,b⟩ := h.some
  obtain ⟨c⟩ := M.fam w
  let a : M.Args w := ⟨fun _ => n,fun _ => X,fun _ => c⟩
  have e : M.low M.upper a (prevent q) := (M.statement_iff _).mp p a
  have t := M.low_mp e (M.closed_bad a h)
  have g := t (S.unit w) n
  rw [move_unit] at g
  exact M.low_refute g b

theorem obstruction {r : ℕ} (n : M.Natural) (i : M.Induction) (h : M.Adequate r)
    {X : M.R.D w} (b : M.Bad q X) : ¬ derives (Tagged.T r) q.declared :=
  fun d => M.impossible b (M.lang.sound (M.validate n i) (M.family h) (reduce q d))

#print axioms obstruction
end GapStudy.Refutation.Worlds
