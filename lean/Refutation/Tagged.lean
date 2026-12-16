import Refutation.Pair
import Refutation.Sound
import ThreeSort.Sorts

/-! The three sorts are tagged first-order objects. -/
namespace GapStudy.Refutation.Worlds
open OneY.PairPTO.ACA.Second Formula Function ThreeSort Tagged
variable {S : Site} (M : Worlds S) {w v : S.W}

inductive Val (w : S.W) where
  | n (x : M.N.D w)
  | r (x : M.R.D w)
  | c (x : M.F.D w)

def send (f : S.Hom w v) : M.Val w → M.Val v
  | .n x => .n (M.N.map f x)
  | .r x => .r (M.R.map f x)
  | .c x => .c (M.F.map f x)

abbrev union : Fibre S where
  D := M.Val
  map f := M.send f
  one := by intro w x; cases x <;> simp [send]
  two := by intro w v u f g x; cases x <;> simp [send]

def same : M.Val w → M.Val w → Prop
  | .n x, .n y => M.eqN.app x y
  | .r x, .r y => M.eqR.app x y
  | .c x, .c y => M.eqF.app x y
  | _, _ => False

def tagOf : M.Val w → ℕ
  | .n _ => 0
  | .r _ => 1
  | .c _ => 2

def tagRel : ℕ → M.Val w → M.Val w → Prop
  | 0, x, _ => M.tagOf x = 0
  | 1, x, _ => M.tagOf x = 1
  | 2, x, _ => M.tagOf x = 2
  | 3, .n x, .r y => M.lower.app x y
  | 4, .r x, .c y => M.upper.app x y
  | i+5, .n x, .n y => (M.pred i).app x y
  | _, _, _ => False

theorem refl_same (x : M.Val w) : M.same x x := by
  cases x with
  | n => exact (M.equiv _).refl _
  | r => exact (M.lower.equivalence _).refl _
  | c => exact (M.upper.equivalence _).refl _

theorem equate (w : S.W) : Equivalence (M.same (w:=w)) where
  refl := M.refl_same
  symm {x y} e := by
    cases x <;> cases y <;> simp only [same] at * <;> try contradiction
    · exact (M.equiv _).symm e
    · exact (M.lower.equivalence _).symm e
    exact (M.upper.equivalence _).symm e
  trans {x y z} e t := by
    cases x <;> cases y <;> cases z <;> simp only [same] at * <;> try contradiction
    · exact (M.equiv _).trans e t
    · exact (M.lower.equivalence _).trans e t
    exact (M.upper.equivalence _).trans e t

theorem agree (k : ℕ) {x x' y y' : M.Val w} (a : M.same x x') (b : M.same y y') :
    M.tagRel k x y ↔ M.tagRel k x' y' := by
  cases x <;> cases x' <;> simp only [same] at a <;> try contradiction
  all_goals cases y <;> cases y' <;> simp only [same] at b <;> try contradiction
  all_goals rcases k with _|_|_|_|_|k
  all_goals first | exact Iff.rfl | exact M.compatible _ a b | exact (M.agrees _ a).trans (M.lower.iff b _) | exact (M.lower.sat_cong M.raw a _).trans (M.upper.iff b _)

theorem incE (f : S.Hom w v) {x y : M.Val w} (e : M.same x y) :
    M.same (M.send f x) (M.send f y) := by
  cases x <;> cases y <;> simp only [same,send] at * <;> try contradiction
  · exact M.eqN.keep f e
  · exact M.eqR.keep f e
  exact M.eqF.keep f e

theorem incR (f : S.Hom w v) {k} {x y : M.Val w} (e : M.tagRel k x y) :
    M.tagRel k (M.send f x) (M.send f y) := by
  cases x <;> cases y
  all_goals rcases k with _|_|_|_|_|k
  all_goals first | exact e | exact M.lower.keep f e | exact M.upper.keep f e | exact (M.pred _).keep f e

theorem regE (x y : M.Val w) (a : ∀ ⦃v⦄ (f : S.Hom w v), ∃ u, ∃ g : S.Hom v u,
    M.same (M.send (S.comp f g) x) (M.send (S.comp f g) y)) : M.same x y := by
  obtain ⟨u,g,b⟩ := a (S.unit w)
  cases x <;> cases y <;> first | exact b | exact M.eqN.reg _ _ a | exact M.eqR.reg _ _ a | exact M.eqF.reg _ _ a

theorem regR (k : ℕ) (x y : M.Val w) (a : ∀ ⦃v⦄ (f : S.Hom w v), ∃ u, ∃ g : S.Hom v u,
    M.tagRel k (M.send (S.comp f g) x) (M.send (S.comp f g) y)) : M.tagRel k x y := by
  obtain ⟨u,g,b⟩ := a (S.unit w)
  cases x <;> cases y
  all_goals rcases k with _|_|_|_|_|k
  all_goals first | exact b | exact M.lower.reg _ _ a | exact M.upper.reg _ _ a | exact (M.pred _).reg _ _ a

abbrev lang : Language M.union where
  same := M.same
  rel := M.tagRel
  equiv := M.equate
  cong := M.agree
  incE := M.incE
  incR := M.incR
  regE := M.regE
  regR := M.regR

@[simp] theorem union_map (f : S.Hom w v) (x : M.Val w) :
    M.union.map f x = M.send f x := rfl

@[simp] theorem send_tag (f : S.Hom w v) (x : M.Val w) : M.tagOf (M.send f x) = M.tagOf x := by
  cases x <;> rfl

theorem tag_iff {k : ℕ} (l : k < 3) (σ : ℕ → M.Val w) (i : ℕ) :
    M.lang.force σ (tag k i) ↔ M.tagOf (σ i) = k := by
  have : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases this with rfl|rfl|rfl <;> rfl

end GapStudy.Refutation.Worlds
