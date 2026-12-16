import ReplayBlock.Allow

namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Tower (Warp)
variable {m s t u v i j x y n : ℕ} {p w : Position m}
  {Y : Diagram} {r : Line} {f g : Fn} {F : Warp}

theorem Start.physical (a : Start w s u i j F)
    (e : Ends w.X n Y r) (g : w.first≤n)
    (l : (w.B w.u).atN (cell m j s) ≤ n)
    (k : Wire m w.B s u i w.u j F)
    (z : Signal m w.B s u i w.u F (w.B w.u).atN r) :
    Trigger w (a.layout Y r) := by
  have q := (wall_lt m j s).le.trans a.full
  have t := w.path.track.strict ((Nat.sub_le _ 1).trans_lt (wall_lt ..)) a.full
  have b := w.path.room q (e.kept (t.trans_le l))
  apply a.trigger e (by rw [z.cut];exact z.input e.ok) g l z.cut
  · rw [z.min]
    exact (b.end_before k.loose).track.le (Nat.zero_le _) (by
      unfold beginAt;split;exact (wall_lt ..).le;exact Nat.zero_le _)
  exact fun _ l => (b.sends k.loose z e.ok (fun _ _ => rfl) l).symm

theorem identity_trigger (a : 0 < i) (p : i<w.c 0) :
    ∃ Y r, Trigger w ((identity_start a p).layout Y r) := by
  have t : cell m i 0<cell m (w.c 0) 0 := increasing_cells p (Nat.zero_le _)
  obtain ⟨Y,e⟩ := w.path.pair t w.start
  have b := (identity_start a p).full
  have l := w.path.track.pos ((by decide : 0<2).trans (cell_pos ..)) b
  refine ⟨Y,_,(identity_start a p).trigger e l le_rfl (w.path.track.le t.le w.start)
    rfl (w.path.track.le (Nat.zero_le _) b) ?_⟩
  intro x h
  rw [show plain.atSlot=id from rfl,span_id]
  exact (move_low _ (w.path.track.strict h b)).symm

#print axioms Start.physical
#print axioms identity_trigger
end GapStudy.Station
