import Station.Initial

/-! Marked positions on one physical path are linearly ordered.
A stored diagram is only required to share its earlier physical rows,
not to be an initial segment of the current diagram. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 Refutation Refutation.Lineage
variable {m : ℕ} {x y z t : Mark m} {p q r : Position m}

theorem Earlier.trans (h : Earlier x y) (e : Earlier y z) : Earlier x z :=
  Lineage.Prev.trans (T:=lineages m) h e

def Prior (x y : Mark m) := x=y ∨ Earlier x y

namespace Prior
theorem refl (x : Mark m) : Prior x x := .inl rfl
theorem trans (h : Prior x y) (l : Prior y z) : Prior x z := by
  rcases h with rfl|h
  · exact l
  rcases l with rfl|l
  · exact .inr h
  exact .inr (h.trans l)

theorem to_old (h : Prior x y) (l : Earlier y z) : Earlier x z := by
  rcases h with rfl|h
  · exact l
  exact h.trans l

theorem of_old (h : Earlier x y) (l : Prior y z) : Earlier x z := by
  rcases l with rfl|l
  · exact h
  exact h.trans l

theorem common {B : Book} {u i} (h : Prior x (key m B u i)) :
    x=key m B x.level x.column := by
  rcases h with rfl|h
  · rfl
  exact coordinates h

theorem level {B : Book} {u i} (h : Prior x (key m B u i)) : x.level≤u := by
  rcases h with rfl|h
  · exact le_rfl
  exact (at_coord h).level

theorem column {B : Book} {u i} (h : Prior x (key m B u i)) (e : x.level=u) :
    x.column ≤ i := by
  rcases h with rfl|h
  · exact le_rfl
  exact ((at_coord h).col e).le

theorem earlier_by {B : Book} {u i} (p : 0 < i) (h : Prior x (key m B u i))
    (e : Prior y (key m B u i)) (l : x.level<y.level ∨ x.level=y.level ∧ x.column<y.column) :
    Earlier x y := by
  have b : 0<x.column := by
    rcases h with rfl|h
    · exact p
    exact (at_coord h).1
  rcases l with t|⟨t,r⟩
  · have d := t.trans_le e.level
    have c : peak m x.column<(B x.level).stop := by
      rcases h with rfl|h
      · exact False.elim (Nat.lt_irrefl _ d)
      exact (at_coord h).front d
    have v := (prev_spot (B:=B) (m:=m) (j:=y.column)).mpr ⟨t,b,c⟩
    exact ⟨false,Eq.mpr (congrArg₂ Mark.prev h.common e.common) v⟩
  have v := (same_spot (B:=B) (m:=m)).mpr ⟨t,b,r⟩
  exact ⟨true,Eq.mpr (congrArg₂ Mark.same h.common e.common) v⟩

theorem cases (h : Prior x p.loc) (e : Prior y p.loc) : Earlier x y ∨ Prior y x := by
  rcases lt_trichotomy x.level y.level with l|l|l
  · exact .inl (h.earlier_by p.rack.initial e (.inl l))
  · rcases lt_trichotomy x.column y.column with t|t|t
    · exact .inl (h.earlier_by p.rack.initial e (.inr ⟨l,t⟩))
    · exact .inr (.inl (e.common.trans ((by rw [l,t] :
        key m p.B y.level y.column=key m p.B x.level x.column).trans h.common.symm)))
    exact .inr (.inr (e.earlier_by p.rack.initial h (.inr ⟨l.symm,t⟩)))
  exact .inr (.inr (e.earlier_by p.rack.initial h (.inl l)))

end Prior

theorem Connection.prior {f : Move x y} (h : Connection f) : Prior x y := by
  rcases h with t|t
  · exact .inl t.1
  exact .inr t.2.prev

theorem Position.Stored.trans (e : p.Stored q) (h : q.Stored r) : p.Stored r :=
  ⟨h.rank.trans e.rank,e.place.trans_le (q.first_le.trans h.place.le),
    e.localRows.trans (h.localRows.low (e.place.le.trans q.first_le))⟩

end GapStudy.Station
