import ZThree.DoubleRequests

/-! Preserve all ordinary tests at their old indices, adding
the auxiliary guards solely on the disjoint family copy. -/
namespace GapStudy.ThreeSort.Double
open Function Tagged Arithmetic OneY.PairPTO.ACA.Second Formula
open OmegaY.PTO.Gap
variable {M : Model} (S : ℚ → M.F → Prop)
noncomputable section

def assignAux : ℕ → Carrier M → Carrier M → Prop
  | n+5, .f a, _ => S (invFun addr n) a
  | n, x, y => assign M n x y

theorem well : Sorted (assignAux S) :=
  ⟨(sorted M).N,(sorted M).R,(sorted M).F,(sorted M).extR,(sorted M).extF⟩

def place : Iso M (model (well S)) where
  n := (iso M).n
  r := (iso M).r
  f := (iso M).f
  rel := by
    intro i x y
    change assignAux S (5+i) (.n x) (.n y) ↔ M.pred i x y
    rw [Nat.add_comm]
    rfl
  low := fun _ _ => Iff.rfl
  high := fun _ _ => Iff.rfl

theorem accurate_place (i : ℚ) (x : M.F) :
    layer (well S) i ((place S).f x) ↔ S i x := by
  change assignAux S (5+addr i) (.f x) (.f x) ↔ S i x
  rw [Nat.add_comm,assignAux,leftInverse_invFun addr_inj]

theorem restore_low (p : OneY.PairPTO.ACA.Second.Formula) :
    Valid (assignAux S) (fun _ => True) (liftFormula p) ↔
      Valid M.pred (Arithmetic.Reals M) p :=
  (statement_iff (well S) ⟨fun _ => False,trivial⟩ _).trans
    (((place S).valid _).trans (low_iff M p))

theorem restore_base (t : Numeric M) :
    ∀ p ∈ base, Valid (assignAux S) (fun _ => True) p := by
  rintro _ ⟨p,h,rfl⟩
  exact (restore_low S p).mpr (t.base _ h)

theorem restore_ax {r : ℕ} {a : Request r} (e : a.satisfied M S) :
    Valid (assignAux S) (fun _ => True) a.ax :=
  (a.ax_iff (well S) ⟨fun _ => False,trivial⟩).mpr
    (a.satisfies_iso (place S) (accurate_place S) e)

#print axioms restore_ax
#print axioms restore_base
end
end GapStudy.ThreeSort.Double
