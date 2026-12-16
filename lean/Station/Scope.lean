import Station.Book

/-! The markers strictly available before a given station. -/
namespace GapStudy.Station
open IBLP GapStudy.Refutation
variable {m i j s t r u v n : ℕ} {B E : Book} {x y : Mark m}

@[simp] theorem Page.at_trim (p : Page) (l : i ≤ n) :
    (p.trim n).atN i = p.atN i := if_pos l
@[simp] theorem Page.row_trim (p : Page) (l : i ≤ n) :
    (p.trim n).row i = p.row i := if_pos l

@[simp] theorem key_level (B : Book) (m u i : ℕ) : (key m B u i).level = u := rfl
@[simp] theorem key_col (B : Book) (m u i : ℕ) : (key m B u i).column = i := rfl

theorem key_old (B : Book) (m i : ℕ) (h : s<u) : (key m B u i).book s=B s :=
  Book.low B _ h

theorem key_in (B : Book) (m u i : ℕ) :
    (key m B u i).book u = (B u).trim (top m i) := Book.at_end _ _ _

theorem key_eq (h : key m B u i=key m E v j) : u=v ∧ i=j :=
  ⟨congrArg Mark.level h,congrArg Mark.column h⟩

theorem key_restrict (B : Book) (l : i ≤ j) (m u : ℕ) :
    key m (key m B u j).book u i = key m B u i :=
  congrArg (Mark.mk _ _) (Book.limit_self B u (top_mono l))

theorem key_back (B : Book) (l : v<u) (m i j : ℕ) :
    key m (key m B u j).book v i = key m B v i :=
  congrArg (Mark.mk _ _) (Book.limit_low _ _ l _)

theorem same_key :
    Mark.same x (key m B u i) ↔ x.level=u ∧ 0<x.column ∧ x.column < i ∧
      x=key m B u x.column := by
  change (x.level=u ∧ 0<x.column ∧ x.column < i ∧ x=key m (key m B u i).book u x.column) ↔ _
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c,d.trans (key_restrict _ c.le _ _)⟩
  rintro ⟨a,b,c,d⟩
  exact ⟨a,b,c,d.trans (key_restrict _ c.le _ _).symm⟩

theorem prev_key :
    Mark.prev x (key m B u i) ↔ x.level<u ∧ 0<x.column ∧
      peak m x.column < (B x.level).stop ∧ x=key m B x.level x.column := by
  constructor
  · rintro ⟨a,b,c,d⟩
    change x.level<u at a
    rw [key_old B m _ a] at c
    exact ⟨a,b,c,d.trans (key_back _ a _ _ _)⟩
  rintro ⟨a,b,c,d⟩
  exact ⟨a,b,by rwa [key_old _ _ _ a],d.trans (key_back _ a _ _ _).symm⟩

theorem same_spot :
    Mark.same (key m B u i) (key m B v j) ↔ u=v ∧ 0 < i ∧ i<j := by
  rw [same_key]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,fun ⟨p,h,t⟩ => ⟨p,h,t,by rw [key_col,p]⟩⟩

theorem prev_spot :
    Mark.prev (key m B u i) (key m B v j) ↔ u<v ∧ 0 < i ∧ peak m i < (B u).stop := by
  rw [prev_key]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,fun ⟨p,h,t⟩ => ⟨p,h,t,rfl⟩⟩

theorem prev_or :
    (lineages m).Prev x y ↔ Mark.prev x y ∨ Mark.same x y := by
  constructor
  · rintro ⟨(_|_),p⟩
    · exact .inl p
    exact .inr p
  rintro (p|p)
  · exact ⟨false,p⟩
  exact ⟨true,p⟩

theorem coordinates (p : (lineages m).Prev x (key m B u i)) :
    x=key m B x.level x.column := by
  rcases prev_or.mp p with v|v
  · exact (prev_key.mp v).2.2.2
  obtain ⟨e,_,_,c⟩ := same_key.mp v
  rwa [e]

def Inside (m : ℕ) (B : Book) (u i v j : ℕ) :=
  0 < j ∧ ((v<u ∧ peak m j < (B v).stop) ∨ (v=u ∧ j < i))

theorem inside_iff :
    (lineages m).Prev (key m B v j) (key m B u i) ↔ Inside m B u i v j := by
  rw [prev_or,prev_spot,same_spot,Inside]
  tauto

theorem at_coord (p : (lineages m).Prev x (key m B u i)) : Inside m B u i x.level x.column :=
  inside_iff.mp ((coordinates p) ▸ p)

theorem Inside.trans {k l : ℕ} (p : Inside m B u i v j) (q : Inside m B v j k l) :
    Inside m B u i k l :=
  inside_iff.mp ((inside_iff.mpr q).trans (inside_iff.mpr p))

theorem Inside.level (p : Inside m B u i v j) : v ≤ u := by
  rcases p.2 with t|t <;> omega

theorem Inside.col (p : Inside m B u i v j) (e : v=u) : j < i := by
  rcases p.2 with t|t <;> omega

theorem Inside.front (p : Inside m B u i v j) (e : v<u) : peak m j < (B v).stop :=
  (p.2.resolve_right (fun t => e.ne t.1)).2

theorem here_earlier (h : Mark.same x y) (p : Mark.same y (key m B u i)) :
    x=key m B u x.column := (same_key.mp (Mark.same_same h p)).2.2.2

end GapStudy.Station
