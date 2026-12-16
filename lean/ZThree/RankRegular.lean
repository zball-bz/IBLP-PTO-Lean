import ZThree.Regularity

/-! Every represented gamma table gives regular open values for
all its cells, by internal lexicographic induction on endpoint
and slot. -/
namespace GapStudy.ThreeSort.Local.Obj.Clock
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G g z b i x p y : Obj D} {φ : Query}

theorem prev_regular (H : Gauge W K P G) (o : Ordinal z) (v : mem (pair b i) (Clock z))
    (h : ∀ k, mem k (Clock z) → Earlier k (pair b i) → AllRegular P g k)
    (n : ℕ) (x y : Obj D) : Regular P (Signals W K G g b i n x y) := by
  rcases n with _|(_|(_|(_|n)))
  · exact H.force.position_stable x
  · exact const_regular _ _
  · by_cases d : EarlierEnd b x
    · exact (const_regular P (EarlierEnd b x)).conj
        (regular_read (h x (clock_down o v d) (rows_before d)) y)
    exact (const_regular P False).congr fun _ _ => iff_of_false id fun e => d e.1
  · by_cases d : mem x i
    · refine ((const_regular P (mem x i)).conj
        (regular_read (h _ (clock_same v d) (rows_at d)) y)).congr ?_
      exact fun _ _ => same_iff.symm
    exact (const_regular P False).congr fun _ _ => iff_of_false id fun e => d e.1
  exact const_regular _ _

theorem Table.stable (H : Gauge W K P G) (h : Table W K P G φ z g)
    (u : W.has z) (o : Ordinal z) (t : W.has g) :
    ∀ k, mem k (Clock z) → AllRegular P g k := by
  have w := equations H φ u o
  refine w.wf.simple w.dom (regular_test H.force.has t) ?_
  intro k m ih x _
  obtain ⟨b,i,l,d,rfl⟩ := (mem_product _ _ _).mp m
  obtain ⟨j,v⟩ := mem_clock.mp m
  have z := prev_regular H o m ih
  have e := Scope.down (Scope.adj u u) l
  obtain ⟨a,q,y⟩ := pred_exists e
  have p := φ.regular z a (inputs i x)
  have s := (H.force.position_stable b).conj p
  refine ((const_regular _ (before x b)).conj s).congr ?_
  intro r c
  rw [h.evaluates j v,body_at q y,and_iff_right c]
  rfl

theorem Table.signal_regular (H : Gauge W K P G) (h : Table W K P G φ z g)
    (u : W.has z) (o : Ordinal z) (t : W.has g) (k : mem (pair b i) (Clock z))
    (n : ℕ) (x y : Obj D) : Regular P (Signals W K G g b i n x y) :=
  prev_regular H o k (fun j m _ => h.stable H u o t j m) n x y

theorem gamma_regular (H : Gauge W K P G) (φ : Query) (u : W.has b) (i x : Obj D) :
    Regular P (Gamma W K P G φ b i x) := by
  by_cases q : Ordinal b ∧ Here i
  · obtain ⟨g,m,t⟩ := table H φ u q.1
    have d := t.stable H u q.1 m _ (mem_clock.mpr ⟨.inr rfl,q.2⟩)
    exact (regular_read d x).congr fun _ _ => (gamma_read H u q.1 m t q.1 (.inr rfl) q.2).symm
  exact (const_regular _ False).congr fun _ _ => iff_of_false id fun e => q ⟨e.1,e.2.1⟩

#print axioms gamma_regular
end GapStudy.ThreeSort.Local.Obj.Clock
