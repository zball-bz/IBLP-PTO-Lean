import Station.Switch

namespace GapStudy.Station.Position
open IBLP IBLP.Shift IBLP.WF030 YNext
variable {m s : ℕ}

theorem startAt (a : Position m) (p : s<a.n) :
    ∃ v : Position m, s ≤ v.n ∧ Mark.prev a.loc v.loc ∧
      (geo m).SimpleStep a v ∧ IBLP.Shift.R v.X < IBLP.Shift.R a.X := by
  have j := a.rack.positive p.le
  have e := a.rack.lt p le_rfl
  obtain ⟨E,Y,t⟩ := a.path.switch j e le_rfl (a.rack.base le_rfl)
  let v : Position m := ⟨Y,E,a.u+1,a.c,s,t.rack (a.rack.low p.le) rfl,t.path⟩
  have c := a.rack.le (Nat.zero_le _) p.le
  have r : a.loc.prev v.loc := t.room a.rack.initial c
  have px : cell m (a.c 0) 0 ≤ peak m (a.c s) := cell_mono c (Nat.zero_le _)
  have q : a.first < v.first := by
    change _ < (E (a.u+1)).atN (cell m (a.c 0) 0)
    unfold first
    rw [t.previous.addr _ px]
    exact t.path.meet (Nat.lt_succ_self _)
      (px.trans t.station.old.le) (cell_mono c (Nat.zero_le _)) ((by decide : 0<2).trans (cell_pos ..))
  have z : a.first ≤ (a.B a.u).atN (peak m (a.c s)) :=
    a.path.track.le px (Nat.le_of_lt (early_top e m))
  have u := keep a v t.move.le q.le (t.before.low ((Nat.sub_le _ _).trans z))
  exact ⟨v,le_rfl,r,⟨t.move.le,u,t.ordinary c a.rack.initial⟩,t.move⟩

theorem switch (m : ℕ) : (geo m).StartNew :=
  fun s => ⟨s+1,fun w h => startAt w h⟩

#print axioms switch
end GapStudy.Station.Position
