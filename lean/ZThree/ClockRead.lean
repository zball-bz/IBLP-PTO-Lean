import ZThree.RankOrder

/-! The two ways a row of the marked-table recursion may consult
an earlier row: a smaller endpoint with any slot, or the present
endpoint with a smaller slot. In the latter case the endpoint need
not itself be an object of the stage being queried.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A K : Space D} {z b g h i j k x y p d u : Obj D}

namespace Clock
def Read (g k d p : Obj D) := ∃ u, before u g ∧ At g k u ∧ At u d p

def EarlierEnd (b k : Obj D) := ∃ x, mem x b ∧ ∃ j, Here j ∧ k=pair x j

def Lower (g b k d p : Obj D) := EarlierEnd b k ∧ Read g k d p

def Same (g b i j d p : Obj D) :=
  mem j i ∧ ∃ k, before k g ∧ k=pair b j ∧ Read g k d p

theorem read_iff : Read g k d p ↔ ∃ u, At g k u ∧ At u d p :=
  exists_congr fun _ => and_iff_right_of_imp fun h => h.1.bounds.2

theorem same_iff : Same g b i j d p ↔ mem j i ∧ Read g (pair b j) d p := by
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨_,_,rfl,v⟩
    exact v
  intro t
  obtain ⟨_,u,_⟩ := read_iff.mp t
  exact ⟨_,u.bounds.1,rfl,t⟩

theorem earlier_pair : EarlierEnd b (pair x j) ↔ mem x b ∧ Here j := by
  refine ⟨?_,fun m => ⟨_,m.1,_,m.2,rfl⟩⟩
  rintro ⟨_,m,_,n,e⟩
  obtain ⟨rfl,rfl⟩ := pair_injective e
  exact ⟨m,n⟩

theorem lower_pair : Lower g b (pair x j) d p ↔ mem x b ∧ Here j ∧ Read g (pair x j) d p :=
  (and_congr earlier_pair Iff.rfl).trans and_assoc

theorem rows_before : EarlierEnd b k → Earlier k (pair b i) := by
  rintro ⟨x,m,j,_,rfl⟩
  exact (lex_pair _ _).mpr (.inl m)

theorem rows_at (e : mem j i) : Earlier (pair b j) (pair b i) :=
  (lex_pair _ _).mpr (.inr ⟨rfl,e⟩)

theorem clock_down (o : Ordinal z) (v : mem (pair b i) (Clock z)) (t : EarlierEnd b k) :
    mem k (Clock z) := by
  obtain ⟨x,m,j,u,rfl⟩ := t
  have l := ((pair_mem_product _ _ _ _).mp v).1
  exact (pair_mem_product _ _ _ _).mpr ⟨(ord_adj o).1 _ l _ m,u⟩

theorem clock_same (v : mem (pair b i) (Clock z)) (t : mem j i) :
    mem (pair b j) (Clock z) := by
  obtain ⟨a,u⟩ := mem_clock.mp v
  exact mem_clock.mpr ⟨a,(ordinal_ord _).1 _ u _ t⟩

theorem read_congr (q : ∀ y, At g k y ↔ At h k y) :
    Read g k d p ↔ Read h k d p := by
  rw [read_iff,read_iff]
  exact exists_congr fun _ => and_congr (q _) Iff.rfl

theorem lower_congr (o : Ordinal z) (v : mem (pair b i) (Clock z))
    (e : Align (Clock z) Earlier (pair b i) g h) :
    Lower g b k d p ↔ Lower h b k d p :=
  and_congr_right fun w => read_congr (e _ (clock_down o v w) (rows_before w))

theorem same_congr (v : mem (pair b i) (Clock z))
    (e : Align (Clock z) Earlier (pair b i) g h) :
    Same g b i j d p ↔ Same h b i j d p := by
  rw [same_iff,same_iff]
  exact and_congr_right fun w => read_congr (e _ (clock_same v w) (rows_at w))

end Clock
#print axioms Clock.lower_congr
#print axioms Clock.same_congr
end GapStudy.ThreeSort.Local.Obj
