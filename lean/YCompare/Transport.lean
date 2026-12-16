import YCompare.Flat

/-! At a level-zero cut, the native 1-Y copy of parents is exactly
the copy of two-point rows. The proof includes the displaced root
at every seam, and external parents that must remain fixed. -/
namespace YCompare.Flat
open IBLP IBLP.WF030 OneY OneY.PairPTO.Native
open OneY.Numeric (findBadRoot findBadRoot_sound expandValues expandValues_of_badRoot
  reconstructedValues_length badAtTerminalContext expandedMountain_active)
variable {s : ZeroY.Expr}

def chart (s : ZeroY.Expr) := fun c => idx ((word s).row.forest.parent c)
def draw (s : ZeroY.Expr) : Diagram := rows (chart s) s.values.length
@[simp] theorem draw_length (s : ZeroY.Expr) : (draw s).length = s.values.length := len _ _

structure UnitHeight (s : ZeroY.Expr) : Prop where
  shallow : Shallow 1 s
  cap : ∀ i, i < s.values.length → (level (word s) 0).height i ≤ 1

section
variable (C : TerminalCopy.Context)
local notation "a" => C.coordinates.y
local notation "x" => C.coordinates.x
local notation "L" => C.coordinates.length

theorem parent_seam (h : C.level = 0) (b : ℕ) :
    C.parent 0 (a+b*L) = (C.mountain.row 0).parent a := by
  cases b with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    exact C.parent_original C.coordinates.root_lt_last 0
  | succ b =>
    have e : a+(b+1)*L = C.coordinates.encode x b := by
      have := C.coordinates.root_add_length
      rw [Nat.succ_mul,CopyCoordinates.Context.encode]
      omega
    rw [e,C.parent_encode C.coordinates.root_lt_last le_rfl b 0,if_pos ⟨rfl,h.le⟩]

theorem parent_slot (h : C.level=0) {i : ℕ} (l : i<L) (b : ℕ) :
    C.parent 0 (a+b*L+i) =
      ((C.mountain.row 0).parent (a+i)).map (C.coordinates.parentCopy b) := by
  by_cases e : i=0
  · subst i
    rw [Nat.add_zero,Nat.add_zero,parent_seam C h]
    cases hp : (C.mountain.row 0).parent a with
    | none => rfl
    | some p => rw [Option.map_some,C.coordinates.parentCopy_good b ((C.mountain.row _).parent_left hp)]
  have t := C.coordinates.root_add_length
  have u : a+i<x := by omega
  have r : a+b*L+i=C.coordinates.encode (a+i) b := by
    rw [CopyCoordinates.Context.encode];omega
  rw [r,C.parent_encode (by omega) u.le,if_neg (fun p => u.ne p.1)]

theorem parent_step (h : C.level=0) (k i : ℕ) (l : i < L) :
    idx (C.parent 0 (x+k*L+i)) =
      if idx (C.parent 0 (a+k*L+i)) ≤ a+k*L
      then idx (C.parent 0 (a+k*L+i))
      else idx (C.parent 0 (a+k*L+i)) + L := by
  have t := C.coordinates.root_add_length
  have r : x+k*L+i=a+(k+1)*L+i := by rw [Nat.succ_mul];omega
  rw [r,parent_slot C h l,parent_slot C h l]
  cases hp : (C.mountain.row 0).parent (a+i) with
  | none => simp [idx]
  | some p =>
    by_cases v : p<a
    · simp only [Option.map_some, C.coordinates.parentCopy_good _ v,idx,Option.getD_some]
      rw [if_pos (by omega)]
    · simp only [Option.map_some, C.coordinates.parentCopy_bad _ (Nat.le_of_not_gt v),
        idx,Option.getD_some,Nat.succ_mul]
      rw [if_neg (by omega)]
      omega

theorem cap_copy {j : ℕ} (h : ∀ v, v < x → C.mountain.height v ≤ 1) : C.height j ≤ 1 := by
  have u := C.coordinates.root_lt_last
  rw [TerminalCopy.Context.height]
  split
  · exact h _ (by assumption)
  split
  · exact h _ u
  have z := C.coordinates.source_bounds j
  exact h _ (by omega)
end

theorem draw_drop (s : ZeroY.Expr) : (draw s).dropLast=rows (chart s) (s.values.length-1) := by
  unfold draw
  cases s.values.length with
  | zero => rfl
  | succ i => rw [append,List.dropLast_concat,Nat.add_sub_cancel]

theorem prefix_agree (s : ZeroY.Expr) (n : ℕ) :
    (word (Numeric.expand s n)).row.AgreesBelow (word s).row (s.values.length-1) :=
  word_agrees (fun _ h => Numeric.expandValues_prefix _ _ _ h)

theorem transfer (s : ZeroY.Expr) (h : UnitHeight s) (n : ℕ) :
    UnitHeight (Numeric.expand s n) ∧ draw (Numeric.expand s n)=fs (draw s) n := by
  let t := Numeric.expand s n
  let x := s.values.length-1
  have pre := prefix_agree s n
  have sh : Shallow 1 t := Shallow.expand h.shallow n
  cases hr : findBadRoot s.values s.legal (s.values.length-1) with
  | none =>
    have drop : t.values=s.values.take x :=
      Numeric.expandValues_of_no_parent _ _ n ((Numeric.findBadRoot_none_iff _ _ _).mp hr)
    have l : t.values.length=x := by rw [drop,List.length_take,Nat.min_eq_left (by unfold x;omega)]
    have v : (active (draw s)).pivot=0 := by
      have q := (Numeric.findBadRoot_none_iff _ _ _).mp hr
      change (word s).row.forest.parent (s.values.length-1)=none at q
      by_cases z : s.values.length=0
      · rw [draw,z];rfl
      have e : s.values.length=x+1 := by unfold x;omega
      have a : chart s x=0 := by unfold chart x;rw [q];rfl
      rw [draw,e,append,a];simp [active];rfl
    refine ⟨⟨sh,?_⟩,?_⟩
    · intro i b
      change i<t.values.length at b
      rw [l] at b
      change Numeric.height (word t).row i ≤ 1
      rw [pre.height b]
      exact h.cap i (by unfold x at b;omega)
    · change rows (chart t) t.values.length = _
      rw [fs,if_pos v,draw_drop,l]
      exact ext (fun i b => congrArg idx (pre.2 i b))
  | some z =>
    obtain ⟨k,j,y⟩ := z
    have bad := (findBadRoot_sound _ _ _ hr).2
    have lt : y<x := (Numeric.rows (Numeric.layers (word s) k).row j).forest.parent_left bad.1
    have u : x<s.values.length := by unfold x at *;omega
    obtain rfl : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Shallow.bound h.shallow u bad))
    have b := (level (word s) 0).parent_source bad.1
    obtain rfl : j=0 := by have := h.cap x u;change j < (level (word s) 0).height x at b;omega
    let C := badAtTerminalContext (word s) bad
    have f : t.values.length=x+n*(x-y) := by
      change (expandValues s.values s.legal n).length=_
      rw [expandValues_of_badRoot _ _ _ hr,reconstructedValues_length]
    have old : ∀ i, i<x → chart s i = idx (C.parent 0 i) := by
      intro i l
      rw [C.parent_original (show i<C.coordinates.x from l)]
      rfl
    have new : ∀ i, i<t.values.length → chart t i = idx (C.parent 0 i) := by
      intro i l
      have e := Numeric.expandValues_parent_of_badRoot _ _ n hr 0 0 l
      rw [expandedMountain_active _ bad] at e
      exact congrArg idx e
    refine ⟨⟨sh,?_⟩,?_⟩
    · intro i m
      have e := Numeric.expandValues_height_of_badRoot _ _ n hr 0 m
      rw [expandedMountain_active _ bad] at e
      exact e.trans_le (cap_copy C fun v l => h.cap _ (l.trans u))
    · have a : chart s x=y+1 := by
        have e : (word s).row.forest.parent x=some y := bad.1
        rw [chart,e];rfl
      change rows (chart t) t.values.length = fs (rows (chart s) s.values.length) _
      rw [ext new,f,show s.values.length=x+1 by unfold x at *;omega]
      exact (expand_many lt a old (parent_step C rfl) n).symm

#print axioms parent_step
#print axioms transfer
end YCompare.Flat
