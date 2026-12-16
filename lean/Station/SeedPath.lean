import Station.Seed

namespace GapStudy.Station.Seed
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.TR
open YNext YNext.Band
variable {m n i j t s : ℕ} {X : Diagram}

theorem prev_row (l : j<m) :
    line (seed m) (slot (j+1))=TR.start (slot j) (slot (j+1)) :=
  (read (Nat.succ_le_succ l.le) (Nat.zero_lt_of_lt (slot_low _))
    (layers_road _).ends.2).trans (layers_row j)

theorem spine_edge (l : i<Station.wall m 1) : Qedge (seed m) (spine i) (spine (i+1)) := by
  rw [wall_one] at l
  match i with
  | 0 | 1 | 2 | 3 | 4 =>
    exact Qedge.lift (X:=layers 0) ⟨by decide,by decide,rfl⟩ (earlier (Nat.zero_le _))
  | j+5 =>
    have e : j<m := by omega
    refine ⟨slot_mono j,((layers_road (j+1)).ends.2.trans (earlier
      (show j+1≤m+1 by omega)).length_le),?_⟩
    change (line (seed m) (slot (j+1))).father=slot j
    rw [prev_row e];rfl

theorem parent (l : t≤m+1) : Qedge (seed m) (right m t) (right m (t+1)) := by
  have u := (data m).rows t (by rw [trail_len];exact l)
  change Shape (lineAt m t) _ at u
  have e : (lineAt m t).father=right m t := by
    rw [←u.dstFather (by rw [count l];omega),count l,show t+2-2=t by omega]
    exact dest l (Nat.le_succ _)
  refine ⟨e ▸ u.left,by rw [seed_end,right];omega,?_⟩
  rw [right,generated l,e]

theorem track (m : ℕ) : Track (seed m) (axis m) (peak m 1) := by
  refine ⟨?_⟩
  intro i l
  rcases lt_or_ge i (Station.wall m 1) with h|h
  · rw [axis_low h.le,axis_low h]
    exact spine_edge h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [axis_high,Nat.add_assoc,axis_high]
  exact parent (by unfold peak cell at l;omega)

theorem last (m) : axis m (peak m 1)=(seed m).length := by
  rw [peak,← cell_plus,axis_high,show 1+(m+1)=m+1+1 by omega,right,seed_end]

theorem at_one (l : t≤m+1) :
    line (seed m) (axis m (cell m 1 t))=lineAt m t := by
  rw [←cell_plus,axis_high,Nat.add_comm 1,right,generated l]

theorem large (l : t≤m+1) : 1<(lineAt m t).period := by
  have v := (data m).parts (i:=t) (by rw [trail_len];exact l)
  rw [lineAt,v.1]
  change 1<2+t+_
  omega

theorem flat (l : t≤m+1) :
    Face (line (seed m) (axis m (cell m 1 t)))
      (fun i => axis m (Station.wall m 0+i)) (fun i => axis m (Station.wall m 1+i))
      (1+t) := by
  rw [at_one l]
  have d (i) (p : i≤t+2) :
      (lineAt m t).atN i=axis m (Station.wall m 0+i) :=
    (front l p).trans (axis_source (by omega)).symm
  have q := count l
  refine ⟨large l,d 0 (by omega),?_,?_,?_⟩
  · rw [Line.pivot,q,show t+2-1=1+t by omega,d _ (by omega)]
  · rw [Line.center,q,show 1+t+1=t+2 by omega,d _ le_rfl]
  intro i p
  exact ⟨i,by omega,d _ (by omega),d _ (by omega),(dest l (by omega)).trans (axis_high ..).symm⟩

theorem fixed (l : i≤4) : axis m i=i := by rw [axis_low (by rw [wall_one];omega),first l]

def book (m : ℕ) : GapStudy.Station.Book := fun _ => page (seed m) (axis m) (peak m 1)

theorem home (m) : Home m (book m 0) := by
  have p := earlier (m:=m) (Nat.zero_le _)
  have e (i : ℕ) (l : 0 < i) (k : i≤5) :
      (book m 0).row i=line (layers 0) i := by
    change line (seed m) (axis m i)=_
    have v : i≤Station.wall m 1 := by rw [wall_one];omega
    rw [axis_low v,show spine i=i by
      rcases k.eq_or_lt with rfl|t
      · rfl
      exact first (by omega)]
    exact lineInitial p k l
  refine ⟨fun _ l => fixed l,(e 3 (by decide) (by decide)),(e 4 (by decide) (by decide)),
    fun _ => e 5 (by decide) (by decide),?_⟩
  intro l
  change line (seed m) (axis m (top m 0))=
    TR.start (axis m (cell m 0 (m-1))) (axis m (top m 0))
  rw [axis_low (i:=top m 0) (slot_lt (by decide : 0<1) (Nat.le_succ m)).le,
    axis_low (slot_lt (by decide : 0<1) (by omega : m-1≤m+1)).le]
  have t : m-3<m := by omega
  rw [top_zero,cell,wall_zero,show 2+1+(m-1)=m-3+5 by omega,show m+3=m-3+1+5 by omega,
    spine_slot,spine_slot,prev_row t]

end GapStudy.Station.Seed
