import Station.Repetition

/-! The groups for set induction all use the same physical diagram.
Only their heads and their designated supports differ. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 YNext

theorem Ends.base {X Y : Diagram} {n : ℕ} {r : Line} (e : Ends X n Y r) {x : ℕ}
    (l : x<n) : SameRows X (Y++[r]) x :=
  (e.kept l).trans (SameRows.of_prefix (List.prefix_append _ _) (e.kept l).2.1)

namespace Position
variable {m s a b i j : ℕ} {w : Position m} {X : Diagram} {E : Book}

abbrev cap (w : Position m) := floorAt m (w.c w.n) m
abbrev roll (w : Position m) := repeats (w.c 0) (w.c w.n)

theorem cap_before (w : Position m) : w.cap<top m (w.c w.n) :=
  (Nat.lt_succ_self _).trans_eq (floor_succ ..)

theorem cap_le (h : s<w.n) : top m (w.c s)≤w.cap := by
  have e : top m (w.c s)<top m (w.c w.n) := top_strict m (w.rack.lt h le_rfl)
  exact Nat.le_of_lt_succ (e.trans_eq (floor_succ ..).symm)

theorem roll_input (p : 0<w.n) :
    ∃ X, Rolling m w.B w.u (w.c 0) (w.c w.n) m X ∧
      IBLP.Shift.R X ≤ IBLP.Shift.R w.X ∧ SameRows w.X X (w.first-1) := by
  have q := w.rack.chain p le_rfl
  obtain ⟨Y,r,t,h⟩ := w.path.expose (q _ le_rfl) le_rfl
  have b := w.path.track.strict w.cap_before le_rfl
  have e := w.path.move (Front.refl ..) ((top_mono w.rack.initial).trans (cap_le p)) w.cap_before.le
    (t.base b) t.ok
  have f : Rolling m w.B w.u (w.c 0) (w.c w.n) m (Y++[r]) := by
    refine ⟨t.ok,e,w.rack.lt p le_rfl,Nat.le_succ _,.inl w.rack.initial,?_,?_,fun _ l => q _ l.le⟩
    · rw [lastLine]
      exact h.horizontal rfl (Nat.le_succ _) (q _ le_rfl).wire.last
    simpa only [List.length_append,List.length_singleton,t.index] using! b
  exact ⟨_,f,path_rank w.path.std t.goes,t.base (by
    have y : w.first ≤ (w.B w.u).atN w.cap := w.path.track.le
      ((cell_mono le_rfl (Nat.zero_le m)).trans (cap_le p)) w.cap_before.le
    exact (Nat.sub_le _ _).trans_lt (y.trans_lt b))⟩

abbrev Rows (w : Position m) (X : Diagram) (b : ℕ) (E : Book) :=
  RunState m w.B E w.u (w.c 0) (w.c w.n) m X b

theorem roll_room (p : s<w.n) (l : i≤b) :
    top m (w.roll i (w.c s)) ≤ floorAt m (w.roll b (w.c w.n)) m :=
  rolled_slot l (Nat.le_succ _) (Nat.le_succ _) (cap_le p)

def group (p : s<w.n) (r : w.Rows X b E) (i : ℕ) (l : i≤b) : Position m where
  X := expand X b
  B := E
  u := w.u
  c := w.roll i ∘ w.c
  n := s
  rack := (r.moved i l).rack (w.rack.low p.le) (cap_le p) (repeats_low w.rack.initial)
  path := r.path.trim (top_mono (w.rack.initial.trans_le (repeats_le _ _ _ _ |>.trans
    ((repeats_strict _ _ _).monotone (w.rack.le (Nat.zero_le _) p.le))))) (roll_room p l)

theorem group_move (p : s<w.n) (r : w.Rows X b E) (l : i≤b) :
    Continues (m+1) w.loc (group p r i l).loc := by
  have h := Nat.zero_lt_of_lt p
  have g := wall_lt m (w.c 0) m
  exact (r.moved i l).continues (repeats_le ..) (cap_le h)
    (r.early.low ((Nat.sub_le _ 1).trans (g.le.trans (cap_le h)))) (fun _ t => repeats_low t)

theorem group_first (p : s<w.n) (r : w.Rows X b E) (l : i≤b) :
    w.first ≤ (group p r i l).first := by
  have h := Nat.zero_lt_of_lt p
  have d : cell m (w.c 0) 0 ≤ w.cap := (cell_mono le_rfl (Nat.zero_le _)).trans (cap_le h)
  have e := roll_room (w:=w) h l
  exact (r.early.addr _ d).trans_le (r.path.track.le (cell_mono (repeats_le ..) le_rfl)
    ((cell_mono le_rfl (Nat.zero_le _)).trans e))

theorem group_stash (p : s<w.n) (r : w.Rows X b E) (l : i+1≤b) :
    Stored (group p r i (Nat.le_of_succ_le l)) (group p r (i+1) l) ∧
    Mark.same (group p r i (Nat.le_of_succ_le l)).loc (group p r (i+1) l).loc := by
  have x := w.rack.lt p le_rfl
  have a : w.roll i (w.c s) < w.roll (i+1) (w.c 0) := by
    unfold roll
    rw [repeats_next (w.rack.le (Nat.zero_le _) le_rfl)]
    exact repeats_strict _ _ _ x
  have y := Nat.zero_lt_of_lt p
  have g := (slot_lt a (Nat.le_succ m)).trans (wall_lt _ _ 0)
  exact ⟨⟨le_rfl,r.path.track.strict g ((cell_mono le_rfl (Nat.zero_le _)).trans (roll_room y l)),
    SameRows.refl (group p r i (Nat.le_of_succ_le l)).limit⟩,
    same_spot.mpr ⟨rfl,w.rack.initial.trans_le (repeats_le ..),
     ((repeats_strict _ _ _).monotone (w.rack.le (Nat.zero_le _) p.le)).trans_lt a⟩⟩

end Position
end GapStudy.Station
