import Refutation.Low
import Refutation.Comprehension

/-! Eliminate extensional family membership by an existential real
quantifier. The family prefix is unchanged. A raw comprehension
witness then serves as an extensional one. -/
namespace GapStudy.Refutation
open ThreeSort

def eliminate : Low → Low
  | .elem i j => .neg (.all .real (.neg (.and (Low.realEq (i+1) 0) (.elem 0 j))))
  | .neg p => .neg (eliminate p)
  | .and p q => .and (eliminate p) (eliminate q)
  | .all k p => .all k (eliminate p)
  | p => p

namespace Worlds
variable {S : Site} (M : Worlds S) {w v : S.W} {a b : M.Args w}

theorem realEq (a : M.Args w) (i j : ℕ) :
    M.low M.raw a (Low.realEq i j) ↔ M.eqR.app (a.r i) (a.r j) := by
  constructor
  · intro h v f z
    have t := M.low_both.mp (h f z) (S.unit v)
    rw [move_unit] at t
    exact t
  intro h v f z
  apply M.low_both.mpr
  intro u g
  rw [move_number,← move_comp]
  exact h (S.comp f g) (M.N.map g z)

theorem eliminate_elem (a : M.Args w) (i j : ℕ) :
    M.low M.raw a (eliminate (.elem i j)) ↔ M.upper.app (a.r i) (a.c j) := by
  constructor
  · intro h v f
    by_contra b
    apply h f
    intro u g z t k c
    rw [move_real,← move_comp,← move_comp,low,realEq] at c
    exact b ⟨_,S.comp g k,M.R.map k z,c⟩
  intro h v f t
  obtain ⟨u,g,z,e,c⟩ := h f
  have d := t g z
  rw [← move_comp] at d
  apply M.low_refute d
  rw [low,realEq]
  exact ⟨e,c⟩

theorem eliminate_iff (p : Low) (a : M.Args w) :
    M.low M.raw a (eliminate p) ↔ M.low M.upper a p := by
  induction p generalizing w a with
  | eq | rel | mem => exact Iff.rfl
  | elem i j => exact M.eliminate_elem a i j
  | neg p ih => exact forall_congr' fun _ => forall_congr' fun _ => not_congr (ih _)
  | and p q ih jh => exact and_congr (ih _) (jh _)
  | all k p ih =>
    cases k <;> simp only [eliminate,low,ih]

structure Like (a b : M.Args w) : Prop where
  n (i) : a.n i = b.n i
  r (i) : M.eqR.app (a.r i) (b.r i)
  c (i) : a.c i = b.c i

variable {M}

theorem Like.keep (e : M.Like a b) (f : S.Hom w v) : M.Like (M.move f a) (M.move f b) :=
  ⟨fun i => congrArg _ (e.n i),fun i => M.eqR.keep f (e.r i),fun i => congrArg _ (e.c i)⟩

theorem Like.number (e : M.Like a b) (x : M.N.D w) : M.Like (a.number x) (b.number x) :=
  ⟨fun i => by cases i with | zero => rfl | succ i => exact e.n i,e.r,e.c⟩

theorem Like.real (e : M.Like a b) {x y : M.R.D w} (p : M.eqR.app x y) :
    M.Like (a.real x) (b.real y) :=
  ⟨e.n,fun i => by cases i with | zero => exact p | succ i => exact e.r i,e.c⟩

theorem Like.fam (e : M.Like a b) (x : M.F.D w) : M.Like (a.fam x) (b.fam x) :=
  ⟨e.n,e.r,fun i => by cases i with | zero => rfl | succ i => exact e.c i⟩

variable (M)

theorem like (a : M.Args w) : M.Like a a :=
  ⟨fun _ => rfl,fun _ => (M.lower.equivalence w).refl _,fun _ => rfl⟩

theorem low_like (p : Low) (e : M.Like a b) : M.low M.upper a p ↔ M.low M.upper b p := by
  induction p generalizing w a b with
  | eq i j | rel _ i j => rw [low,low,e.n i,e.n j]
  | mem i j =>
    rw [low,low,e.n i]
    exact M.lower.iff (e.r j) _
  | elem i j =>
    rw [low,low,e.c j]
    exact M.lower.sat_cong _ (e.r i) _
  | neg p ih =>
    exact forall_congr' fun _ => forall_congr' fun f => not_congr (ih (e.keep f))
  | and _ _ ih jh => exact and_congr (ih e) (jh e)
  | all k p ih =>
    cases k
    · exact forall_congr' fun _ => forall_congr' fun f =>
        forall_congr' fun x => ih ((e.keep f).number x)
    exact forall_congr' fun _ => forall_congr' fun f =>
      forall_congr' fun x => ih ((e.keep f).real ((M.lower.equivalence _).refl x))

theorem full_like (p : Full) (e : M.Like a b) : M.full a p ↔ M.full b p := by
  induction p generalizing w a b with
  | low p => exact M.low_like p e
  | neg p ih =>
    exact forall_congr' fun _ => forall_congr' fun f => not_congr (ih (e.keep f))
  | and _ _ ih jh => exact and_congr (ih e) (jh e)
  | all k p ih =>
    cases k
    · exact forall_congr' fun _ => forall_congr' fun f =>
        forall_congr' fun x => ih ((e.keep f).number x)
    exact forall_congr' fun _ => forall_congr' fun f =>
      forall_congr' fun x => ih ((e.keep f).real ((M.lower.equivalence _).refl x))
  | allF p ih =>
    exact forall_congr' fun _ => forall_congr' fun f =>
      forall_congr' fun x => ih ((e.keep f).fam x)

theorem raw_defines {p : Full} {x : M.F.D w}
    (h : ∀ ⦃v⦄ (f : S.Hom w v) (y : M.R.D v),
      M.raw.app y (M.F.map f x) ↔ M.full ((M.move f a).real y) p) :
    M.DefinesR p a x := by
  intro v f y
  constructor
  · intro t
    apply M.full_reg
    intro u g
    obtain ⟨j,k,z,r,d⟩ := t g
    refine ⟨j,k,?_⟩
    rw [move_real,← move_comp]
    rw [← Fibre.two] at d
    exact (M.full_like _ ((M.like _).real r)).mpr ((h _ z).mp d)
  intro t
  exact M.lower.sat_of _ ((M.lower.equivalence _).refl _) ((h _ y).mpr t)

#print axioms eliminate_iff
#print axioms raw_defines
end Worlds
end GapStudy.Refutation
