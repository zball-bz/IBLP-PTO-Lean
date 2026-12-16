import ZThree.ClockRead

/-! The primitive symbols available to the recursive query:
positions, the fixed good-state set, the two strictly earlier
table readings, and the actual numerical vocabulary. -/
namespace GapStudy.ThreeSort.Local.Obj.Clock
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {G g h b i x y p z : Obj D}
    {X : Type} {τ : Input D X} {u v r a d e : X → Obj D}

def Arithmetic (n : ℕ) (x y : Obj D) :=
  ∃ i j, natObj D i=x ∧ natObj D j=y ∧ M.pred n i j

def Signals (W : Scope D) (K : Space D) (G g b i : Obj D) : Symbols D
  | 0, x, _, p => Position W K x p
  | 1, x, _, _ => mem x G
  | 2, k, d, p => Lower g b k d p
  | 3, j, d, p => Same g b i j d p
  | n+4, x, y, _ => Arithmetic n x y

theorem arithmetic_test (t : Numerical W) (n : ℕ) :
    LocalRelation W (Arithmetic n) := by
  obtain ⟨R,d,l⟩ := program_index t n
  intro X τ x y p q
  have o := Mark.const (τ:=τ) t.omega
  refine ((Plain.mem p o).and ((Plain.mem q o).and (d p q))).congr ?_
  intro w
  constructor
  · rintro ⟨h,k,u⟩
    obtain ⟨i,m⟩ := (numbers _).mp h
    obtain ⟨j,f⟩ := (numbers _).mp k
    exact ⟨i,j,m,f,(l _ _).mp (by rwa [m,f])⟩
  rintro ⟨i,j,m,f,h⟩
  rw [←m,←f]
  exact ⟨nat_mem _ _,nat_mem _ _,(l _ _).mpr h⟩

theorem read_test (p : Mark W τ u) (q : Mark W τ v) (a : Mark W τ d) (l : Mark W τ e) :
    Plain W τ (fun w => Read (u w) (v w) (d w) (e w)) := by
  refine Plain.existsPart true p ?_
  intro Y υ π m z k
  exact (Plain.entry (m.pull p) (m.pull q) k).and (Plain.entry k (m.pull a) (m.pull l))

theorem earlier_test (t : Numerical W) (p : Mark W τ u) (q : Mark W τ v) :
    Plain W τ (fun w => EarlierEnd (u w) (v w)) := by
  refine Plain.existsPart false p ?_
  intro Y υ π m x h
  refine Plain.existsPart false (Mark.const t.omega) ?_
  intro Z κ ρ n j k
  exact Plain.pair ((m.trans n).pull q) (n.pull h) k

theorem lower_test (t : Numerical W) (h : Mark W τ r) (p : Mark W τ u)
    (q : Mark W τ v) (j : Mark W τ d) (k : Mark W τ e) :
    Plain W τ (fun w => Lower (r w) (u w) (v w) (d w) (e w)) :=
  (earlier_test t p q).and (read_test h q j k)

theorem same_test (g : Mark W τ r) (h : Mark W τ a) (p : Mark W τ u)
    (q : Mark W τ v) (j : Mark W τ d) (k : Mark W τ e) :
    Plain W τ (fun w => Same (r w) (a w) (u w) (v w) (d w) (e w)) := by
  refine (Plain.mem q p).and (Plain.existsPart true g ?_)
  intro Y υ π m x t
  exact (Plain.pair t (m.pull h) (m.pull q)).and
    (read_test (m.pull g) t (m.pull j) (m.pull k))

theorem signals_eq (W : Scope D) (K : Space D) (G : Obj D)
    (o : Ordinal z) (k : mem (pair b i) (Clock z))
    (v : Align (Clock z) Earlier (pair b i) g h) :
    Signals W K G g b i = Signals W K G h b i := by
  funext n x y p
  apply propext
  rcases n with _|(_|(_|(_|n)))
  · rfl
  · rfl
  · exact lower_congr o k v
  · exact same_congr k v
  rfl

#print axioms signals_eq
#print axioms arithmetic_test
end GapStudy.ThreeSort.Local.Obj.Clock
