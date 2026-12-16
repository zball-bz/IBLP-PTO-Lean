import Station.Trace

/-! A working position keeps the actual whole diagram. The last
reserved row, which can be earlier than its end, determines the
physical support. Records can be stored even off the current path. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 YNext
variable {m u n i j s t d : ℕ} {B : Book} {c : Fn}

structure Rack (m : ℕ) (B : Book) (u : ℕ) (c : Fn) (n : ℕ) : Prop where
  first : Across m B m u 0 (c 0)
  step : ∀ j, j<n → Across m B m u (c j) (c (j+1))

namespace Rack
variable (p : Rack m B u c n)
include p

theorem initial : 0<c 0 := p.first.wire.progress rfl
theorem lt (l : i<j) (t : j≤n) : c i<c j := by
  induction l with
  | refl => exact (p.step _ t).wire.progress rfl
  | @step j l ih => exact (ih (by omega)).trans ((p.step _ t).wire.progress rfl)

theorem le (l : i≤j) (t : j≤n) : c i ≤ c j :=
  l.eq_or_lt.elim (by rintro rfl;exact le_rfl) (fun e => (p.lt e t).le)

theorem positive (a : i≤n) : 0<c i := p.initial.trans_le (p.le (Nat.zero_le _) a)

theorem chain (l : i<j) (t : j≤n) : Across m B m u (c i) (c j) := by
  induction l with
  | refl => exact p.step _ t
  | @step j l ih => exact (ih (by omega)).chain (p.step _ t)

theorem base (l : j≤n) : Across m B m u 0 (c j) := by
  rcases Nat.eq_zero_or_pos j with rfl|t
  · exact p.first
  exact p.first.chain (p.chain t l)

theorem low (l : j≤n) : Rack m B u c j :=
  ⟨p.first,fun _ e => p.step _ (e.trans_le l)⟩

theorem slice (t : i+j≤n) : Rack m B u (fun z => c (i+z)) j :=
  ⟨p.base (by omega),fun _ b => p.step _ (by omega)⟩

end Rack

structure Position (m : ℕ) where
  X : Diagram
  B : Book
  u : ℕ
  c : Fn
  n : ℕ
  rack : Rack m B u c n
  path : Trail m B X u (top m (c n))

namespace Position
variable (a b w : Position m)
abbrev loc := key m a.B a.u (a.c 0)
abbrev first := (a.B a.u).atN (cell m (a.c 0) 0)
abbrev last := (a.B a.u).atN (top m (a.c a.n))

theorem limit : a.last ≤ a.X.length := a.path.end_room
theorem room (h : i≤a.n) : top m (a.c i) ≤ top m (a.c a.n) :=
  top_mono (a.rack.le h le_rfl)
theorem start : cell m (a.c 0) 0 ≤ top m (a.c a.n) :=
  cell_mono (a.rack.le (Nat.zero_le _) le_rfl) (Nat.zero_le _)
theorem first_le : a.first ≤ a.last := a.path.track.le a.start le_rfl
theorem ne : 0 < a.first := a.path.track.pos (by have := cell_pos m (a.c 0) 0;omega) a.start

structure Stored (a b : Position m) : Prop where
  rank : IBLP.Shift.R b.X ≤ IBLP.Shift.R a.X
  place : a.last < b.first
  localRows : SameRows a.X b.X a.last

noncomputable abbrev geo (m : ℕ) : Geometry m where
  W := Position m
  atM := loc
  pay := Position.n
  height x := IBLP.Shift.R x.X
  row := first
  stored := Stored
  past := fun x _ p => x.first_le.trans_lt p.place

theorem Stored.enter {a b : Position m} (h : Stored a b) :
    Trail m a.B b.X a.u (top m (a.c a.n)) :=
  a.path.move (.refl _ _ _) a.path.long le_rfl h.localRows b.path.std

theorem keep (a b : Position m) (r : IBLP.Shift.R b.X ≤ IBLP.Shift.R a.X)
    (l : a.first≤b.first) (p : SameRows a.X b.X (a.first-1)) : (geo m).Retained a b := by
  intro u d
  change Stored u a at d
  have e : u.last ≤ a.first-1 := Nat.le_pred_of_lt d.place
  exact ⟨r.trans d.rank,d.place.trans_le l,d.localRows.trans (p.low e)⟩

def trim (a : Position m) (l : i≤a.n) : Position m where
  X := a.X
  B := a.B
  u := a.u
  c := a.c
  n := i
  rack := a.rack.low l
  path := a.path.trim (top_mono (a.rack.positive l)) (a.room l)

def advance (a : Position m) (t : i+j≤a.n) : Position m where
  X := a.X.take ((a.B a.u).atN (top m (a.c (i+j))))
  B := a.B
  u := a.u
  c z := a.c (i+z)
  n := j
  rack := a.rack.slice t
  path := a.path.slice (top_mono (a.rack.positive t)) (a.room t)

theorem advanced (a : Position m) (t : i+j<a.n) :
    IBLP.Shift.R (a.advance t.le).X < IBLP.Shift.R a.X := by
  have h := a.path.track.strict (top_strict _ (a.rack.lt t le_rfl)) le_rfl
  have l := h.trans_le a.limit
  apply proper_lt (sound030.ofPath a.path.std) (List.take_prefix _ _)
  intro e
  have eq := congrArg List.length e
  rw [List.length_take,Nat.min_eq_left l.le] at eq
  exact l.ne eq

end Position
end GapStudy.Station
