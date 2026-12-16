import TR.Position

/-! Literal repetition for every accessible two-point control.
The theorem is independent of the lengths and the shapes of the rows.
The parameter m counts the total number of copies, starting at the
original occurrence. -/
namespace IBLP.Shift.TR
open WF030

def slide (h w j x : ℕ) := if x<h then x else x+j*w
def tile (V W : Diagram) (j : ℕ) :=
  W.map (pushLine (slide (V.length+1) W.length j))
def series (V W : Diagram) : ℕ → Diagram
  | 0 => V
  | j+1 => series V W j ++ tile V W j

def arm (V W : Diagram) (j : ℕ) : Line :=
  link ((series V W j).length+1) ((series V W (j+1)).length+1)
def dryState (V W : Diagram) (j : ℕ) := series V W (j+1) ++ [arm V W j]
def latch (V W : Diagram) :=
  (V++W) ++ [link (V.length+1) ((V++W).length+1)]

theorem tile_zero (V W : Diagram) : tile V W 0=W := by
  have e : slide (V.length+1) W.length 0=id := by funext x;simp [slide]
  have p : pushLine id = id := by funext r;simp [pushLine]
  rw [tile,e,p,List.map_id]

theorem tile_len (V W : Diagram) (j : ℕ) : (tile V W j).length=W.length := List.length_map _

theorem series_len (V W : Diagram) (j : ℕ) : (series V W j).length=V.length+j*W.length := by
  induction j with
  | zero => simp [series]
  | succ j ih => rw [series,List.length_append,ih,tile_len,Nat.succ_mul,Nat.add_assoc]

theorem series_one (V W : Diagram) : series V W 1=V++W := by
  rw [series,tile_zero];rfl

theorem first_dry (V W : Diagram) : dryState V W 0=latch V W := by
  rw [dryState,arm,series_one];rfl

theorem active_dry (V W : Diagram) (j : ℕ) :
    active (dryState V W j) = arm V W j := by simp [active,dryState]

theorem pure_dry (V W : Diagram) (j : ℕ) : Plain.Pure (dryState V W j) := by
  rw [Plain.Pure,active_dry];rfl

theorem slide_dry (V W : Diagram) (j x : ℕ) :
    shiftPt (dryState V W j) x =
      if x<(series V W j).length+1 then x else x+W.length := by
  rw [Plain.addr (pure_dry ..),active_dry,
    show (arm V W j).pivot=(series V W j).length+1 by rfl,
    dryState,List.length_append,List.length_singleton,series,List.length_append,tile_len,
    show (series V W j).length+W.length+1-((series V W j).length+1)=W.length by omega]

theorem slide_slide (V W : Diagram) (j : ℕ) :
    shiftPt (dryState V W j) ∘ slide (V.length+1) W.length j =
    slide (V.length+1) W.length (j+1) := by
  funext x
  simp only [Function.comp_apply,slide_dry,series_len,slide,Nat.succ_mul]
  split <;> split <;> omega

theorem tile_shift (V W : Diagram) (j : ℕ) :
    (tile V W j).map (transfer (dryState V W j) (active (dryState V W j))) =
      tile V W (j+1) := by
  rw [tile,List.map_map,tile]
  refine List.map_congr_left (fun r _ => ?_)
  simp only [Function.comp_apply,Plain.stars (pure_dry ..),pushLine,List.map_map,slide_slide]

theorem arm_shift (V W : Diagram) (j : ℕ) :
    transfer (dryState V W j) (active (dryState V W j)) (arm V W j)=arm V W (j+1) := by
  simp only [Plain.stars (pure_dry ..),pushLine,arm,link,List.map_cons,List.map_nil,
    slide_dry,series_len,Nat.succ_mul]
  simp only [Line.mk.injEq,List.cons.injEq, true_and, and_true]
  split_ifs <;> omega

theorem advance (V W : Diagram) (j : ℕ) :
    copy (dryState V W j) = dryState V W (j+1) := by
  have d : (dryState V W j).drop ((active (dryState V W j)).pivot-1)=
      tile V W j ++ [arm V W j] := by
    rw [active_dry,show (arm V W j).pivot-1=(series V W j).length by rfl,
      dryState,series,List.append_assoc,List.drop_left]
  have e : (dryState V W j).dropLast = series V W (j+1) := List.dropLast_concat
  rw [copy,e,d,List.map_append,tile_shift,List.map_singleton,arm_shift,
    dryState,series.eq_2 V W (j+1),List.append_assoc]

theorem copy_law (V W : Diagram) (j : ℕ) :
    copies (latch V W) j = dryState V W j := by
  induction j with
  | zero => exact (first_dry ..).symm
  | succ j ih => rw [copies,ih,advance]

variable {V W : Diagram}

theorem latch_pos (V W : Diagram) : 0<(active (latch V W)).pivot := by
  rw [←first_dry,active_dry];exact Nat.zero_lt_succ _

theorem clean_latch (p : Path IBLP.D (latch V W)) (j : ℕ) :
    expand (latch V W) j = series V W (j+1) := by
  have f : Frame (latch V W) :=
    ⟨(sound030.ofPath p).ready (latch_pos ..),(sound030.ofPath p).rows⟩
  have s : Plain.Pure (latch V W) := first_dry V W ▸ pure_dry V W 0
  rw [Plain.raw s f (clean p),copy_law,dryState,List.dropLast_concat]

theorem full_latch (p : Path IBLP.D (latch V W)) (j : ℕ) :
    op (latch V W) (j+2) = series V W (j+2) := by
  rw [expand_op (latch_pos ..),clean_latch p]

theorem limit_latch (p : Path IBLP.D (latch V W)) :
    R (latch V W) = ⨆ j : ℕ, R (series V W (j+2)) := by
  rw [expand_lim (sound030.ofPath p) (latch_pos ..)]
  simp_rw [full_latch p]

#print axioms full_latch
#print axioms limit_latch
end IBLP.Shift.TR
