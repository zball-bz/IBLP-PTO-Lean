import Station.Ramp

namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
variable {m i j n x y l v : ℕ} {B : Book} {X Y : Diagram} {r : Line}

abbrev blk (Y : Diagram) (r : Line) (i : ℕ) : Block := ⟨Y++[r],i⟩

theorem blk_piv (Y : Diagram) (r : Line) (i : ℕ) : (blk Y r i).P=r.pivot := by
  unfold Block.P Block.C blk
  rw [lastLine]

theorem blk_len (Y : Diagram) (r : Line) (i : ℕ) : (blk Y r i).X.length=Y.length+1 :=
  List.length_append

theorem blk_top {x : ℕ} (l : Shift.move Y r x ≤ Y.length+1) :
    (blk Y r 0).φ x = Shift.move Y r x := by
  change pin (Y++[r]) (shiftPt (Y++[r]) x) = _
  rw [shiftPt,lastLine,List.length_append,List.length_singleton]
  exact pinFixed (by rw [List.length_append,List.length_singleton];exact l)

theorem path_rank (p : Path D X) (h : Path X Y) : IBLP.Shift.R Y ≤ IBLP.Shift.R X := by
  rcases pathCases h with rfl|d
  · exact le_rfl
  exact (des_lt (sound030.ofPath p) d).le

namespace Ends
variable (e : Ends X n Y r)
include e

theorem stage (p : 0<r.pivot) (i : ℕ) : AtBlock (blk Y r i) :=
  AtBlock.all (X:=Y++[r]) e.ok (by rw [lastLine];exact p) i

theorem strict (p : 0<r.pivot) (i : ℕ) :
    IBLP.Shift.R (out (blk Y r i)) < IBLP.Shift.R X := by
  change IBLP.Shift.R (expand (Y++[r]) (i+1)) < _
  rw [←expand_op (by rw [lastLine];exact p)]
  exact (step_lt e.ok.sound ⟨by simp,_,rfl⟩).trans_le (path_rank e.original e.goes)

theorem kept_out (p : 0<r.pivot) (i : ℕ) (l : x<n) : SameRows X (out (blk Y r i)) x := by
  have a : Y <+: out (blk Y r i) := by
    have d := (e.stage p i).retained
    change (Y++[r]).dropLast <+: _ at d
    rwa [List.dropLast_concat] at d
  exact (e.kept l).trans (SameRows.of_prefix a (e.kept l).2.1)

theorem input (i : ℕ) (t : 0<x) (l : x<n) : (blk Y r i).row x=line X x := by
  have b := (e.kept l).2.1
  exact (lineInitial (List.prefix_append Y [r]) b t).trans ((e.kept l).2.2 _ t le_rfl).symm

theorem root (p : 0<r.pivot) : (blk Y r 0).φ r.pivot=n := by
  have a := (e.stage p 0).startSite
  rw [←blk_piv Y r 0]
  exact a.trans ((blk_len Y r 0).trans e.index)

end Ends

theorem Trail.getRamp (h : Trail m B X v n) (t : top m j ≤ n) (p : 0<j)
    (e : Ends X ((B v).atN (top m j)) Y r) (a : Turned m B v j Y r) :
    Ramp (blk Y r 0) (B v).atN (Station.turn m j) := by
  let N := (B v).atN (top m j)
  have d := h.lowRoom p t
  have z := d.trans_le (h.track.le (cell_mono le_rfl (Nat.zero_le m)) t)
  have l3 : 3<N := by
    have g := h.initial_size
    have d : 3≤top m 0 := by rw [top_zero];omega
    have u := (h.all 0 (Nat.zero_le v)).path.track.le d ((top_mono (Nat.zero_le _)).trans g)
    rw [h.liftBase 3 (by decide)] at u
    exact u.trans_lt z
  have b := e.stage (by rw [a.cut];decide) 0
  have f : 2<Station.turn m j := by
    have c := wall_strict m p
    rw [wall_zero] at c
    unfold Station.turn;omega
  have u : Station.turn m j < top m j := (Nat.lt_succ_self _).trans_eq (turn_succ _ _)
  have v0 := h.track.strict u t
  have w := e.kept_out (by rw [a.cut];decide) 0 v0
  have pin (x z) (l : z≤Station.turn m j) (y : Shift.move Y r x=(B v).atN z) :
      (blk Y r 0).φ x=(B v).atN z := by
    rw [blk_top _,y]
    rw [y,e.index]
    exact h.track.le (l.trans u.le) t
  refine ⟨b,(blk_piv ..).trans a.cut,?_,?_,?_,f,pin _ _ (by omega) a.low,
    pin _ _ (by omega) a.header,pin _ _ le_rfl a.base⟩
  · rw [blk_len,e.index]
    exact l3
  · rw [e.input _ (by decide) l3]
    have t := (h.all 0 (Nat.zero_le v)).path.row 3 (by decide)
      (by have := h.initial_size;rw [top_one] at this;omega)
    rw [h.liftBase 3 (by decide)] at t
    exact t.symm.trans h.firstHome.small
  exact (h.final.path.move (B:=B) (E:=B) (.refl _ _ _) (u.le.trans t) w).track

#print axioms Trail.getRamp
end GapStudy.Station
