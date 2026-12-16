import ZThree.RankRow

/-! Existence of the entire rank table for each internal ordinal
bound, with all internal natural slots and all conditions. -/
namespace GapStudy.ThreeSort.Local.Obj.Clock
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G g h b i x p y z v : Obj D} {φ : Query}
    {X : Type} {τ : Input D X} {a c d e k l : X → Obj D}

def Equation (W : Scope D) (K : Space D) (P G : Obj D) (φ : Query) (g k y : Obj D) :=
  ∃ b, before b k ∧ ∃ i, before i k ∧ k=pair b i ∧ Row W K P G φ g b i y

def Table (W : Scope D) (K : Space D) (P G : Obj D) (φ : Query) (z g : Obj D) :=
  Complete (Clock z) Earlier (Equation W K P G φ) g

theorem equation_iff :
    Equation W K P G φ g (pair b i) y ↔ Row W K P G φ g b i y := by
  constructor
  · rintro ⟨_,_,_,_,k,p⟩
    obtain ⟨rfl,rfl⟩ := pair_injective k
    exact p
  exact fun p => ⟨_,(before_pair _ _).1,_,(before_pair _ _).2,rfl,p⟩

theorem equation_test (H : Gauge W K P G) (φ : Query)
    (w : Mark W τ a) (t : Mark W τ c) (u : Mark W τ d) :
    Delta W 1 τ (fun z => Equation W K P G φ (a z) (c z) (d z)) := by
  refine Delta.exPart H.rules true t ?_
  intro Y υ π n b k
  refine Delta.exPart H.rules true (n.pull t) ?_
  intro Z ξ ρ l i r
  let j := n.trans l
  exact ((Plain.pair (j.pull t) (l.pull k) r).delta _).and H.rules
    (row_test H φ (j.pull w) (l.pull k) r (j.pull u))

theorem equations (H : Gauge W K P G) (φ : Query) (u : W.has z) (o : Ordinal z) :
    Equations W (Clock z) Earlier (Equation W K P G φ) := by
  have m := Scope.product (Scope.adj u u) H.numbers.omega
  refine ⟨m,Obj.earlier_test W,clock_well H.numbers u,
    fun _ _ _ _ _ g k y => equation_test H φ g k y false,?_,?_,?_⟩
  · intro g h k y _ _ l _ a
    obtain ⟨b,i,e,t,rfl⟩ := (mem_product _ _ _).mp l
    rw [equation_iff,equation_iff]
    unfold Row Qualifies
    exact forall_congr' fun _ => iff_congr Iff.rfl (exists_congr fun _ =>
      and_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl
        (and_congr Iff.rfl (body_local o l a))))
  · intro g k x y _ h _ _ p q
    obtain ⟨b,i,_,_,rfl⟩ := (mem_product _ _ _).mp h
    exact (equation_iff.mp p).unique (equation_iff.mp q)
  intro g k w _ l _
  obtain ⟨b,i,x,y,rfl⟩ := (mem_product _ _ _).mp l
  obtain ⟨a,h,v⟩ := row_exists H φ w (Scope.down (Scope.adj u u) x)
    (Scope.down H.numbers.omega y)
  exact ⟨_,h,equation_iff.mpr v⟩

theorem table (H : Gauge W K P G) (φ : Query) (u : W.has z) (o : Ordinal z) :
    ∃ g, W.has g ∧ Table W K P G φ z g := (equations H φ u o).solve H.schemas

namespace Table

theorem row (q : Table W K P G φ z g) (h : At g (pair b i) y) : Row W K P G φ g b i y :=
  equation_iff.mp (q.1.read h).2.2

theorem present (q : Table W K P G φ z g) (h : mem b z ∨ b=z) (t : Here i) :
    ∃ y, At g (pair b i) y ∧ Row W K P G φ g b i y := by
  obtain ⟨y,_,k⟩ := q.2 _ (mem_clock.mpr ⟨h,t⟩)
  exact ⟨y,k,q.row k⟩

theorem evaluates (q : Table W K P G φ z g) (h : mem b z ∨ b=z) (t : Here i) :
    Read g (pair b i) x p ↔ before x b ∧ mem p P ∧ Body W K P G φ g b i x p := by
  obtain ⟨y,k,r⟩ := q.present h t
  rw [read_iff]
  exact ⟨fun ⟨_,u,c⟩ => (q.row u).read.mp c,fun v => ⟨_,k,r.read.mpr v⟩⟩

end Table
#print axioms table
#print axioms Table.evaluates
end GapStudy.ThreeSort.Local.Obj.Clock
