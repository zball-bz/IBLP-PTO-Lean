import Station.Groups

namespace GapStudy.Station.Position
open IBLP IBLP.Shift IBLP.WF030

theorem batch (m : ℕ) : (geo m).Batch := by
  intro s
  refine ⟨s+1,?_⟩
  intro w p n
  change s<w.n at p
  obtain ⟨X,r,v,b⟩ := roll_input (Nat.zero_lt_of_lt p)
  obtain ⟨E,h⟩ := r.repeat_all n
  let g := fun i => group p h (n-i) (Nat.sub_le ..)
  have z := (r.strict n).trans_le v
  have e : w.first ≤ (w.B w.u).atN w.cap :=
    w.path.track.le ((cell_mono le_rfl (Nat.zero_le m)).trans
      (cap_le (Nat.zero_lt_of_lt p))) w.cap_before.le
  have y := b.trans (r.retained n ((Nat.sub_le _ 1).trans_lt (e.trans_lt r.far)))
  refine ⟨g,fun i => ⟨z.le,keep w (g i) z.le (group_first p h _) y,group_move p h _⟩,
    fun _ _ => le_rfl,?_⟩
  intro i t
  have e : n-i=(n-(i+1))+1 := by omega
  dsimp only [g]
  simp only [e]
  exact group_stash p h (by omega)

#print axioms batch
end GapStudy.Station.Position
