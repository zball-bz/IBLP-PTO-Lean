import OneY.PairPTO.LowerLast

/-!
# Small certificates for actual inherited-ancestry 1-Y steps

In checking a specified bad cell we need not search the higher layers.
Structural evaluation by column fuel follows the approach in
OneY/ReconstructionCompute.lean of Phyrion1343/1Y-Well-Ordering-Lean
(6533b2975f3cafb3582dc8f8127e9ea7144d7e69, Apache-2.0).
The local cell recurrence is adapted to the truncated active tower.
All equations below refer to the pinned WO-PTO-Lean definition.
-/
namespace OneY.YCertificate
open Numeric RootGeometry
variable {s : ZeroY.Expr} {k j x y n : Nat}

abbrev base (s : ZeroY.Expr) := rootedSequence s.values s.legal

theorem root_of_bad {s : ZeroY.Expr} (h : BadAt (base s) k j x y) :
    findBadRoot s.values s.legal x = some ⟨k,j,y⟩ := by
  cases e : findBadRoot s.values s.legal x with
  | none =>
    have v := (base s).rootsOne x ((findBadRoot_none_iff _ _ _).mp e)
    have lt := badAt_value_gt_one h
    have b : (layers (base s) k).row.value x ≤ (base s).row.value x :=
      layers_value_antitone (base s) (Nat.zero_le _) x
    omega
  | some z =>
    exact congrArg some (rootAddress_unique (w:=⟨k,j,y⟩)
      (findBadRoot_sound _ _ _ e).2 h)

theorem computed (s : ZeroY.Expr) (n : Nat) (len : s.values.length - 1 = x)
    (h : BadAt (base s) k j x y) :
    (expand s n).values = (List.range (x + n*(x-y))).map (lowerTowerValues (base s) h 0) := by
  subst x
  change expandValues _ _ _ = _
  rw [expandValues_of_badRoot _ _ _ (root_of_bad h), reconstructedValues,
    assemble_expanded_sequence_lower]
  exact congrArg (fun f => (List.range _).map f) (lowerTowerBase_value _ h (Nat.zero_le _))

def orig (x y c : Nat) := if c < y then c else y + (c-y)%(x-y)

theorem level_zero (a : RootedRow) (h : BadAt a k 0 x y) :
    lowerTowerValues a h k = fun c => (layers a k).row.value (orig x y c) := by
  rw [lowerTowerValues_active]
  funext c
  exact badAtTerminal_value_above a h (Nat.le_refl 0) c

/-- Exact block repetition for a unit difference on the very first row. -/
theorem units (s : ZeroY.Expr) (n : Nat) (len : s.values.length - 1 = x)
    (h : BadAt (base s) 0 0 x y) :
    (expand s n).values =
      (List.range (x + n*(x-y))).map (fun c => s.values[orig x y c]?.getD 1) := by
  rw [computed s n len h, level_zero]
  rfl

def cell (M : RowMountain) (top : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f+1, r, c =>
    if r ≤ M.height c then
      top c + ((List.range' r (M.height c-r)).map fun u =>
        match (M.row u).parent c with
        | none => 0
        | some p => cell M top f u p).sum
    else 0

theorem cell_eq (M : RowMountain) (top : Nat → Nat) (f : Nat) :
    ∀ r c, c < f → cell M top f r c = Reconstruction.value M top r c := by
  induction f with
  | zero => intro r c hc; omega
  | succ f ih =>
    intro r c hc
    rw [cell, Reconstruction.value_eq]
    by_cases hr : r ≤ M.height c
    · simp only [hr, ↓reduceIte]
      congr 2
      apply List.map_congr_left
      intro u _
      unfold Reconstruction.parentValue
      cases hp : (M.row u).parent c with
      | none => rfl
      | some p =>
        have hp' := (M.row u).parent_left hp
        exact ih u p (by omega)
    · simp [hr]

def read (M : RowMountain) (top : Nat → Nat) (c : Nat) := cell M top (c+1) 0 c
theorem read_eq (M : RowMountain) (top : Nat → Nat) :
    Reconstruction.value M top 0 = read M top := by
  funext c
  exact (cell_eq M top (c+1) 0 c (Nat.lt_succ_self _)).symm

theorem active (a : RootedRow) (h : BadAt a k j x y) :
    lowerTowerValues a h k = read (badAtTerminalContext a h).toRowMountain
      (fun c => topValue (layers a k).row (orig x y c)) := by
  rw [lowerTowerValues_active]
  exact read_eq _ _

theorem below (a : RootedRow) (h : BadAt a k j x y) {i} (hi : i < k) :
    lowerTowerValues a h i = read (badAtLowerContext a h hi).toRowMountain
      (lowerTowerValues a h (i+1)) := by
  rw [lowerTowerValues_succ a h hi,read_eq]

theorem lower (s t : ZeroY.Expr) (len : t.values.length = s.values.length)
    (pre : t.values.dropLast = s.values.dropLast)
    (pos : 0 < t.values.getLast?.getD 0)
    (le : t.values.getLast?.getD 0 ≤ s.values.getLast?.getD 0) : ExpansionPath s t := by
  cases l : t.values.length with
  | zero =>
    have u := List.eq_nil_of_length_eq_zero l
    simp [u] at pos
  | succ x =>
    have sl := len.symm.trans l
    have lastt : t.values.getLast? = t.values[x]? := by
      rw [List.getLast?_eq_getElem?,l]; rfl
    have lasts : s.values.getLast? = s.values[x]? := by
      rw [List.getLast?_eq_getElem?,sl]; rfl
    rw [lastt] at pos le
    rw [lasts] at le
    have b : x < t.values.length := by omega
    have a : x < s.values.length := by omega
    rw [List.getElem?_eq_getElem b, Option.getD_some] at pos le
    rw [List.getElem?_eq_getElem a, Option.getD_some] at le
    have order : t.values[x] ≤ (PairPTO.Native.word s).row.value x := by
      change _ ≤ s.values[x]?.getD 1
      rwa [List.getElem?_eq_getElem a,Option.getD_some]
    obtain ⟨u,p,lu,keep,val⟩ := PairPTO.Native.lower_last s sl pos order
    suffices u = t by rwa [← this]
    apply ZeroY.Expr.ext
    apply List.ext_getElem (lu.trans l.symm)
    intro i hi ht
    rcases Nat.eq_or_lt_of_le (show i ≤ x by omega) with e | e
    · subst i
      change u.values[x]?.getD 1 = _ at val
      rwa [List.getElem?_eq_getElem hi, Option.getD_some] at val
    · have h := congrArg (fun v : List Nat => v[i]?) pre
      simp only [List.dropLast_eq_take,l,sl,Nat.add_sub_cancel,
          List.getElem?_take_of_lt e] at h
      have q := (keep i e).symm.trans h.symm
      simpa only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem ht,Option.some.injEq]
        using q

#print axioms units
end OneY.YCertificate
