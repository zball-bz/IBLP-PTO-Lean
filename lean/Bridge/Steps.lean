import IBLPShift.Seeds
import OneYTruth.PairPTO.ActualOrdinal

/-! An obstruction for the literal `op` addresses from IBLP030.lean.
The parameter g can be any function, even nonmonotone or noncomputable.
Only its values at 0, 1 and 2 are used.  This does not concern an
alternative indexing convention, maps with variable numbers of steps,
or the order of all strict descendants. -/
namespace GapStudy.Steps
open IBLP IBLP.WF030 IBLP.Shift
open OneY.Numeric

theorem constant_or_injective (s : ZeroY.Expr) :
    (∀ i j : ℕ, OneY.Numeric.expand s i = OneY.Numeric.expand s j) ∨
      Function.Injective (OneY.Numeric.expand s) := by
  cases h : findBadRoot s.values s.legal (s.values.length-1) with
  | none =>
    left
    have m := (findBadRoot_none_iff _ _ _).mp h
    intro i j
    exact ZeroY.Expr.ext ((expandValues_of_no_parent _ _ i m).trans
      (expandValues_of_no_parent _ _ j m).symm)
  | some z =>
    right
    have l : z.column < s.values.length - 1 :=
      (rows (layers (rootedSequence s.values s.legal) z.layer).row z.row).forest.parent_left
        (findBadRoot_sound _ _ _ h).2.1
    intro i j e
    have a := congrArg (fun u : ZeroY.Expr => u.values.length) e
    change (expandValues _ s.legal i).length = (expandValues _ s.legal j).length at a
    rw [expandValues_of_badRoot _ _ i h,expandValues_of_badRoot _ _ j h,
      reconstructedValues_length,reconstructedValues_length] at a
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt l) (Nat.add_left_cancel a)

abbrev Below := Beneath IBLP.B

def next (s : Below) (h : s.val ≠ []) (n : ℕ) : Below :=
  let p := below_path Path.belowB s
  let r := sound030.ofPath p
  ⟨op s.val n,(fromD (p.next n (r.always n))).1,List.lt_trans (r.smaller h n) s.property.2⟩

def fourRows : Below :=
  let p := sound030.ofPath Path.belowB
  ⟨op IBLP.B 0,(fromD (Path.belowB.next 0 (p.always 0))).1,p.smaller (by decide) 0⟩

def three := next fourRows (by decide) 0
def two := next three (by decide) 0

theorem literal_children :
    two.val = IBLP.base.take 2 ∧ three.val = IBLP.base ∧
    next two (by decide) 0 ≠ next two (by decide) 1 ∧
    next two (by decide) 1 = next two (by decide) 2 ∧
    next three (by decide) 1 ≠ next three (by decide) 2 := by
  refine ⟨rfl,rfl,?_,Subtype.ext rfl,?_⟩
  · intro h
    exact absurd (congrArg (fun x : Below => x.val.length) h) (by decide)
  intro h
  exact absurd (congrArg (fun x : Below => x.val.length) h) (by decide)

/-- Even an injection into the entire set of legal expressions is
impossible if every edge is to be copied with one global reindexing.
In particular this rules it out for the generated suborder. -/
theorem no_global_reindex (E : Below → ZeroY.Expr) (inj : Function.Injective E) (g : ℕ → ℕ)
    (step : ∀ (s : Below) (h : s.val ≠ []) (n : ℕ),
      E (next s h n) = OneY.Numeric.expand (E s) (g n)) : False := by
  obtain ⟨_,_,a,b,c⟩ := literal_children
  have ne : OneY.Numeric.expand (E two) (g 0) ≠ OneY.Numeric.expand (E two) (g 1) :=
    fun e => a (inj ((step two (by decide) 0).trans (e.trans (step two (by decide) 1).symm)))
  have u := (constant_or_injective (E two)).resolve_left (fun h => ne (h _ _))
  have e : g 1 = g 2 :=
    u ((step two (by decide) 1).symm.trans ((congrArg E b).trans (step two (by decide) 2)))
  apply c
  apply inj
  rw [step,step,e]

#print axioms constant_or_injective
#print axioms literal_children
#print axioms no_global_reindex
end GapStudy.Steps
