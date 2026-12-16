import YCompare.Comparison

/-! Direct inverse by scanning row pivots. No search over ordinal
ranks is involved. In particular it works for the empty diagram. -/
namespace YCompare.Flat
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt findBadRoot findBadRoot_sound
  findBadRoot_none_iff Step StrictDescent ExpansionPath step_iff_nonempty)
open OneY.PairPTO (rho below_rho rho_lt_iff)
open Ordinal
variable {s t : ZeroY.Expr}

def localValue (xs : List ℕ) (pivot : ℕ) : ℕ :=
  match pivot with
  | 0 => 1
  | p+1 => xs[p]?.getD 0 + 1

def readRow (xs : List ℕ) (r : Line) := xs ++ [localValue xs r.pivot]
def decode (X : Diagram) := X.foldl readRow []

theorem local_eq (h : UnitHeight s) {i : ℕ} (m : i<s.values.length) :
    localValue (s.values.take i) (chart s i) = s.values[i] := by
  have digit (j : ℕ) (l : j < s.values.length) : (word s).row.value j=s.values[j] := by
    change s.values[j]?.getD 1=_
    rw [List.getElem?_eq_getElem l]
    rfl
  cases e : findBadRoot s.values s.legal i with
  | none =>
    have a : (word s).row.forest.parent i = none := (findBadRoot_none_iff _ _ _).mp e
    have r := (word s).rootsOne _ a
    rw [digit i m] at r
    rw [chart,a,r]
    rfl
  | some z =>
    obtain ⟨k,j,y⟩ := z
    have a := (findBadRoot_sound _ _ _ e).2
    obtain rfl : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Shallow.bound h.shallow m a))
    have b := (level (word s) 0).parent_source a.1
    obtain rfl : j=0 := by have := h.cap i m;change j < (level (word s) 0).height i at b;omega
    have parent : (word s).row.forest.parent i = some y := a.1
    have yi := (word s).row.forest.parent_left parent
    have v : (word s).row.value i = (word s).row.value y + 1 := a.2
    rw [digit _ m,digit _ (yi.trans m)] at v
    rw [chart,parent,v]
    change (s.values.take i)[y]?.getD 0 + 1 = _
    rw [List.getElem?_take_of_lt yi,List.getElem?_eq_getElem (yi.trans m)]
    rfl

theorem decode_pre (h : UnitHeight s) {n : ℕ} (l : n ≤ s.values.length) :
    decode (rows (chart s) n) = s.values.take n := by
  induction n with
  | zero => simp [rows,decode]
  | succ n ih =>
    rw [append,decode,List.foldl_append]
    change readRow (decode (rows (chart s) n)) (point _ _) = _
    rw [ih (Nat.le_of_succ_le l),readRow,List.take_succ_eq_append_getElem l]
    exact congrArg (fun v => s.values.take n ++ [v]) (local_eq h l)

theorem decode_draw (h : UnitHeight s) : decode (draw s)=s.values :=
  (decode_pre h le_rfl).trans List.take_length

theorem stable (z : Path IBLP.D (draw s)) (h : UnitHeight s) (p : ExpansionPath s t) :
    UnitHeight t ∧ Path (draw s) (draw t) := by
  induction p with
  | refl => exact ⟨h,.here _⟩
  | tail _ n ih =>
    obtain ⟨u,f⟩ := transfer _ ih.1 n
    refine ⟨u,?_⟩
    rw [f]
    apply ih.2.trans
    exact fs_path (sound030.ofPath (z.trans ih.2)) n

#print axioms local_eq
#print axioms decode_draw
#print axioms stable
end YCompare.Flat
