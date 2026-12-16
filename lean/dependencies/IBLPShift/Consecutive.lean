import IBLPShift.Fixed
import IBLPShift.Comparison

/-! Consecutive approximations are separated by at least one epsilon
step, with an exact address for the step above the whole seed. -/
namespace IBLP.Shift
open WF030 Ordinal OneY.PairPTO
open scoped Ordinal
variable {X : Diagram}

theorem scan_bound (X U V : Diagram) (b : Book) :
    (scan U.length X b U).length+V.length ≤
      (scan (U++V).length X b (U++V)).length := by
  suffices h : ∀ n, ∀ U V X : Diagram, U.length=n → ∀ b,
      (scan U.length X b U).length+V.length ≤
        (scan (U++V).length X b (U++V)).length from h _ _ _ _ rfl b
  intro n
  induction n with
  | zero =>
    intro U V X l b
    rw [List.eq_nil_of_length_eq_zero l,List.nil_append,List.length_nil,scan]
    exact scanSize _ _ _
  | succ n ih =>
    intro U V X l b
    cases U with
    | nil => contradiction
    | cons r t =>
      rw [List.length_cons] at l
      rw [List.cons_append,List.length_cons,List.length_cons,scan,scan]
      split
      · exact ih t V _ (by omega) _
      simp only [List.map_append]
      simpa only [List.length_map,List.length_append] using
        ih (t.map (raiseAfter (X.length+1) (gap X (markCompletion X b r)).length))
          (V.map (raiseAfter (X.length+1) (gap X (markCompletion X b r)).length)) _
          (by rw [List.length_map];omega)
          (b++(gap X (markCompletion X b r))::
            List.replicate (gap X (markCompletion X b r)).length [])

theorem expand_grows (f : Frame X) (n : Nat) :
    (expand X n).length<(expand X (n+1)).length := by
  obtain ⟨t,eq⟩ := (f.each n).ready.start
  let V := replacement (copies X n)::t
  have long := f.ready.longer f.ctrl n
  have d : (copies X (n+1)).dropLast.drop (X.length-1)=
      (copies X n).dropLast.drop (X.length-1) ++ V := by
    rw [copies,eq,List.drop_append_of_le_length (by rw [List.length_dropLast];omega)]
  unfold expand
  rw [d]
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _))
    (scan_bound _ _ V _)

theorem next_basic (p : Path IBLP.D X) (g : Many X) (v : 1<(active X).pivot) (n : ℕ) :
    Path (op X (n+3)) (after (op X (n+2))) := by
  have h := sound030.ofPath p
  have z : 0<(active X).pivot := by omega
  have f := bare_of h z
  have a : 0<(op X (n+2)).length := by
    rw [expand_op z];have := f.ready.sizeExpand f.ctrl (n+1);omega
  refine next_inside (p.next (n+3) (h.always _)) (wide_step h (clean p) g v (n+1))
      (h.nested (by omega)) a ?_
  rw [expand_op z,expand_op z]; exact expand_grows f.toFrame _

theorem consecutive (d n : Nat) :
    epsilonAbove (R (op (F d) (n+2))) ≤ R (op (F d) (n+3)) := by
  have p := F_path d
  have h := sound030.ofPath p
  have q := next_basic p (F_many d) (by rw [F_pivot];decide) n
  have f := bare_of h (by rw [F_pivot];decide)
  have a : op (F d) (n+2)≠[] := by
    apply List.ne_nil_of_length_pos
    rw [expand_op f.pos];have := f.ready.sizeExpand f.ctrl (n+1);omega
  rw [← after_eq a ((p.next _ (h.always _)).trans q)]
  rcases pathCases q with e|e
  · exact le_of_eq (congrArg R e.symm)
  exact (des_lt (h.next _) e).le

theorem recover {x y : Ordinal.{0}} (hx : ω^x=x) (hy : ω^y=y) :
    epsilonAbove x = epsilonAbove y ↔ x=y := by
  refine ⟨fun eq => ?_,fun h => congrArg _ h⟩
  rcases lt_trichotomy x y with l|h|l
  · exact ((epsilonAbove_lt y).not_ge (eq ▸ epsilonAbove_le l hy)).elim
  · exact h
  exact ((epsilonAbove_lt x).not_ge (eq.symm ▸ epsilonAbove_le l hx)).elim

open OmegaY.PTO OmegaY.PTO.Gap OneY.PairPTO.Calibration
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

theorem seed_fixed (d : ℕ) : ω ^ b (d+1)=b (d+1) := by
  rw [← Final.scale_eq OmegaY.PTO.seven d];exact Fair.scale_fixed d

theorem calibration_iff (d : ℕ) :
    R (after (F d))=woPTO aca₀ {Dynamic.allBands d} ↔ R (F d)=b (d+1) := by
  rw [after_eq (F_ne d) (next_path_F d),(Dynamic.full_exact d).1]
  exact recover (F_fixed _) (seed_fixed _)

theorem gap_relation :
    R (ones 12)=woPTO aca₀ {Dynamic.allBands 1} ↔
      R IBLP.B = type OneY.Numeric.GeneratedLt := by
  rw [at_e1,←rank_calibration.2]
  exact calibration_iff 1

#print axioms consecutive
#print axioms gap_relation
end IBLP.Shift
