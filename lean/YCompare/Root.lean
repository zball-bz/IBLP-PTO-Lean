import YCompare.Transport

/-! Explicit root alignment. The two-row pattern and the word [1,2,4]
have the same children after the harmless first iBLP default index.
Every child is in the region of literal step-by-step translation. -/
namespace YCompare.Flat
open IBLP IBLP.WF030 IBLP.Shift OneY
open OneY.PairPTO (powerWord)
open OneY.PairPTO.Native
open OneY.Numeric (findBadRoot findBadRoot_sound expandValues expandValues_of_badRoot
  reconstructedValues_length badAtTerminalContext expandedMountain_active)

def low : Diagram := [⟨1,[0,1],[]⟩]
def pair : Diagram := after low

theorem pair_path : Path IBLP.D pair := Path.append pair (IBLP.D.drop 2)
theorem low_path : Path IBLP.D low := Path.append low (IBLP.D.drop 1)
def origin : Link := ⟨low,1,by decide,(sound030.ofPath low_path).rows⟩

theorem ren (i : ℕ) : origin.ren (point i i)=point (i+1) (i+1) := by
  have e (j : ℕ) : origin.addr j=j+1 := by
    cases j with
    | zero => rfl
    | succ j =>
      rw [Link.succ]
      change 1+(j+1)=_
      omega
  change Line.mk 1 [origin.addr i,origin.addr (i+1)] []=_
  rw [e,e];rfl

theorem chain (n : ℕ) : origin.rep n=rows id n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Link.rep_next,ih,Link.join,rows,rows,List.range_succ_eq_map,
      List.map_cons,List.map_map,List.map_map]
    change point 0 0 :: _ = _
    congr 1
    apply List.map_congr_left
    exact fun i _ => ren i

theorem pair_expands (n : ℕ) : fs pair n = rows id (n+1) := by
  change fs (IBLP.Shift.extra origin.first origin.base) n=_
  rw [fs,extra_pivot,if_neg (by decide),
    origin.expand_extra le_rfl (sound030.ofPath pair_path) (clean low_path),chain]

/-- This is the actual second expansion of the seed [1,3]. -/
def root : Numeric.GeneratedExpr := ⟨⟨[1,2,4],by simp [ZeroY.Legal]⟩,by
  have h : (powerWord 1 2).val=⟨[1,2,4],by simp [ZeroY.Legal]⟩ :=
    ZeroY.Expr.ext (by decide +kernel)
  rw [←h];exact (powerWord 1 2).property⟩
theorem root_values : root.val.values = [1,2,4] := rfl
theorem root_actual : root = powerWord 1 2 := Subtype.ext (ZeroY.Expr.ext (by decide +kernel))
theorem root_bad :
    findBadRoot root.val.values root.val.legal (root.val.values.length-1) = some ⟨0,1,1⟩ := by decide +kernel

def branch (n : ℕ) : Numeric.GeneratedExpr :=
  ⟨Numeric.expand root.val n,by rw [root_actual]; exact ⟨2,(Numeric.ExpansionPath.single _ 2).tail n⟩⟩

def pivot := badAtTerminalContext (word root.val) (findBadRoot_sound _ _ _ root_bad).2

theorem branch_len (n : ℕ) : (branch n).val.values.length=n+2 := by
  change (expandValues root.val.values root.val.legal n).length=_
  rw [expandValues_of_badRoot _ _ n root_bad,reconstructedValues_length]
  change 2+n*(2-1)=n+2
  omega

theorem pivot_parent (i : ℕ) : idx (pivot.parent 0 i) = i := by
  match i with
  | 0 => rfl
  | 1 => decide +kernel
  | n+2 =>
    have e : n+2=pivot.coordinates.encode 2 n := by
      change n+2=2+n*1
      omega
    have g : (pivot.mountain.row 0).parent 2=some 1 := by decide +kernel
    conv => lhs;rw [e,pivot.parent_encode (show pivot.coordinates.y < 2 from Nat.lt_succ_self 1)
      (show 2 ≤ pivot.coordinates.x from le_rfl) n 0,if_neg (by
        change ¬(2=2 ∧ 1≤0);decide),g,Option.map_some,
      pivot.coordinates.parentCopy_bad n (show pivot.coordinates.y ≤ 1 from le_rfl)]
    change 1+n*1+1=n+2
    omega

theorem pivot_height (i : ℕ) : pivot.height i ≤ 1 := by
  apply cap_copy
  intro j l
  change j<2 at l
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> decide +kernel

theorem branch_flat (n : ℕ) : UnitHeight (branch n).val := by
  have h : Shallow 1 root.val := by rw [root_actual]; exact power_shallow 1 2
  refine ⟨Shallow.expand h n,?_⟩
  intro i m
  have e := Numeric.expandValues_height_of_badRoot _ _ n root_bad 0 m
  rw [expandedMountain_active _ (findBadRoot_sound _ _ _ root_bad).2] at e
  exact e.trans_le (pivot_height _)

theorem draw_branch (n : ℕ) : draw (branch n).val=rows id (n+2) := by
  rw [draw,← branch_len]
  apply ext
  intro i l
  have e := Numeric.expandValues_parent_of_badRoot _ _ n root_bad 0 0 l
  rw [expandedMountain_active _ (findBadRoot_sound _ _ _ root_bad).2] at e
  exact (congrArg idx e).trans (pivot_parent _)

theorem align (n : ℕ) :
    draw (branch n).val = fs pair (n+1) ∧ draw (branch n).val=op pair (n+2) := by
  rw [draw_branch,fs_succ]
  exact ⟨(pair_expands (n+1) |>.symm.trans (fs_succ _ _)), (pair_expands (n+1) |>.symm.trans (fs_succ _ _))⟩

#print axioms root_values
#print axioms branch_flat
#print axioms align
end YCompare.Flat
