import Refutation.Eval

namespace GapStudy.Refutation.Worlds
open ThreeSort
variable {S : Site} (M : Worlds S) {w v : S.W} {a : M.Args w}
  {U : Binary M.R M.F} {p q : Low}

theorem low_keep (f : S.Hom w v) (e : M.low U a p) : M.low U (M.move f a) p := by
  induction p generalizing w v with
  | eq => exact M.eqN.keep f e
  | rel i => exact (M.pred i).keep f e
  | mem => exact M.lower.keep f e
  | elem => exact U.keep f e
  | neg =>
    intro u g
    simpa only [move_comp] using e (S.comp f g)
  | and _ _ i j => exact ⟨i f e.1,j f e.2⟩
  | all k =>
    cases k <;> intro u g x <;> simpa only [move_comp] using e (S.comp f g) x

theorem low_refute (e : M.low U a (.neg p)) : ¬ M.low U a p := by
  simpa only [move_unit] using e (S.unit w)

theorem low_reg (e : ∀ ⦃v⦄ (f : S.Hom w v), ∃ u, ∃ g : S.Hom v u,
    M.low U (M.move (S.comp f g) a) p) : M.low U a p := by
  induction p generalizing w with
  | eq => exact M.eqN.reg _ _ e
  | rel i => exact (M.pred i).reg _ _ e
  | mem => exact M.lower.reg _ _ e
  | elem => exact U.reg _ _ e
  | neg =>
    intro v f d
    obtain ⟨u,g,h⟩ := e f
    rw [move_comp] at h
    exact M.low_refute h (M.low_keep g d)
  | and _ _ i j =>
    constructor
    · apply i
      intro v f
      obtain ⟨u,g,h⟩ := e f
      exact ⟨u,g,h.1⟩
    apply j
    intro v f
    obtain ⟨u,g,h⟩ := e f
    exact ⟨u,g,h.2⟩
  | all k p ih =>
    cases k <;> intro v f x <;> apply ih <;> intro u g
    · obtain ⟨t,j,b⟩ := e (S.comp f g)
      exact ⟨t,j,by simpa only [move_number,move_comp,move_unit,Fibre.two] using b (S.unit t) (M.N.map j (M.N.map g x))⟩
    obtain ⟨t,j,b⟩ := e (S.comp f g)
    exact ⟨t,j,by simpa only [move_real,move_comp,move_unit,Fibre.two] using b (S.unit t) (M.R.map j (M.R.map g x))⟩

theorem low_contra (h : ∀ ⦃v⦄ (f : S.Hom w v), M.low U (M.move f a) (.neg p) → False) :
    M.low U a p := by
  apply M.low_reg
  intro v f
  by_contra t
  exact h f fun _ g b => t ⟨_,g,by rwa [move_comp]⟩

theorem low_imp : M.low U a (p.imp q) ↔
    ∀ ⦃v⦄ (f : S.Hom w v), M.low U (M.move f a) p → M.low U (M.move f a) q := by
  constructor
  · intro e v f d
    apply M.low_contra
    intro u g t
    exact e (S.comp f g) (by rw [move_comp,low];exact ⟨M.low_keep g d,t⟩)
  exact fun e _ f h => M.low_refute h.2 (e f h.1)

theorem low_mp (h : M.low U a (p.imp q)) (b : M.low U a p) : M.low U a q := by
  have e := M.low_imp.mp h (S.unit w)
  rw [move_unit] at e
  exact e b

theorem low_both : M.low U a (p.iff q) ↔
    ∀ ⦃v⦄ (f : S.Hom w v), M.low U (M.move f a) p ↔ M.low U (M.move f a) q := by
  rw [Low.iff,low,low_imp,low_imp]
  exact ⟨fun h _ f => ⟨h.1 f,h.2 f⟩,fun h => ⟨fun _ f => (h f).mp,fun _ f => (h f).mpr⟩⟩

end GapStudy.Refutation.Worlds
