import Station.Position

/-! Reserve an earlier block and advance without changing the
stored row prefix. Costs are independent of the contents of the names. -/
namespace GapStudy.Station.Position
open IBLP IBLP.Shift IBLP.WF030 YNext
variable {m i j k : ℕ}

theorem keep_trim (a : Position m) (l : i≤a.n) : (geo m).Retained a (a.trim l) :=
  keep _ _ le_rfl le_rfl (.refl ((Nat.sub_le _ _).trans
    (a.first_le.trans a.limit)))

theorem keep_advance (a : Position m) (p : i+j<a.n) :
    (geo m).Retained a (a.advance p.le) := by
  have i0 : i≤a.n := by omega
  have h := a.path.track.le (cell_mono (a.rack.le (Nat.zero_le i) i0) (le_rfl : 0≤0))
    (cell_mono (a.rack.le i0 le_rfl) (Nat.zero_le m))
  apply keep _ _ (a.advanced p).le h
  apply (SameRows.take (a.path.support (a.room p.le))).low
  exact (Nat.sub_le _ _).trans (h.trans (a.path.track.le
    (cell_mono (a.rack.le (Nat.le_add_right i j) p.le) (Nat.zero_le m)) (a.room p.le)))

theorem stash (a : Position m) (l : k≤a.n) (t : k < i) (p : i+j<a.n) :
    Stored (a.trim l) (a.advance p.le) := by
  have hi : i≤a.n := by omega
  have d := (slot_lt (a.rack.lt t hi) (Nat.le_succ m)).trans (wall_lt _ _ 0)
  refine ⟨(a.advanced p).le,a.path.track.strict d
    (cell_mono (a.rack.le hi le_rfl) (Nat.zero_le _)),?_⟩
  exact (SameRows.take (a.path.support (a.room p.le))).low
    (a.path.track.le (top_mono (a.rack.le (by omega : k ≤ i+j) p.le)) (a.room p.le))

theorem advance_step (a : Position m) (t : 0 < i) (p : i+j<a.n) :
    a.loc.same (a.advance p.le).loc ∧ (geo m).SimpleStep a (a.advance p.le) := by
  have hi : i≤a.n := by omega
  have e : a.loc.same (a.advance p.le).loc :=
    same_spot.mpr ⟨rfl,a.rack.initial,a.rack.lt t hi⟩
  exact ⟨e,(a.advanced p).le,a.keep_advance p,
    _,across a.rack.initial le_rfl (a.rack.chain t hi) e⟩

theorem reserve (m : ℕ) : (geo m).Reserve := by
  intro k
  refine ⟨2*k+2,?_⟩
  intro a p
  change 2*k+2 ≤ a.n at p
  have l : k≤a.n := by omega
  have e : k+1+k<a.n := by omega
  obtain ⟨v,r⟩ := a.advance_step (Nat.zero_lt_succ k) e
  have keep : (geo m).Retained (a.trim l) (a.advance e.le) := by
    intro u h
    apply r.retained
    change Stored u (a.trim l) at h
    exact ⟨h.rank,h.place,h.localRows⟩
  exact ⟨a.trim l,rfl,le_rfl,a.keep_trim l,le_rfl,a.advance e.le,le_rfl,
    a.stash l (Nat.lt_succ_self k) e,v,r.height,keep,r.edge⟩

theorem ticks (m : ℕ) : (geo m).Ticks := by
  intro k
  refine ⟨k+2,?_⟩
  intro a p
  change k+2 ≤ a.n at p
  have l : 1+k<a.n := by omega
  obtain ⟨_,r⟩ := a.advance_step (Nat.zero_lt_succ _) l
  obtain ⟨f,_⟩ := r.strong
  exact ⟨_,⟨f⟩,le_rfl,a.advanced l⟩

#print axioms reserve
#print axioms ticks
end GapStudy.Station.Position
