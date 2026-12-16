import ZThree.SpanPoint

/-! Exact comparison of the two strictly earlier table queries.
The induction hypothesis ranges over every small-stage input, so
an out-of-domain argument is covered as well.
-/
namespace GapStudy.ThreeSort.Local.Obj.Span
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A : Space D} {P G a p b x y i : Obj D} {φ : Query}
    (U : Span W K A P G φ)

def SameRow (U : Span W K A P G φ) (b i : Obj D) :=
  ∀ x, Inside U.B x → ∀ p, Stronger P U.r p →
    (Read U.small (pair b i) x p ↔ Read U.big (pair (U.up b) i) (U.j x) U.r)

def PriorRows (U : Span W K A P G φ) (b i : Obj D) :=
  ∀ c j, U.Below c → Here j → Earlier (pair c j) (pair b i) → SameRow U c j

theorem smaller (k : U.Below b) (d : mem x b) : mem x (ordinal U.B) := by
  rcases k with u|rfl
  · exact (ordinal_ord _).1 _ u _ d
  exact d

theorem earlier_key (k : U.Below b) (h : Inside U.B x) :
    EarlierEnd (U.up b) (U.j x) ↔ EarlierEnd b x := by
  constructor
  · rintro ⟨z,u,v,q,e⟩
    obtain ⟨a,c,l,m,rfl,u',v'⟩ := U.inv.unpair U.matchUp.toCondensed U.care h e
    exact ⟨_,(U.upper_mem k l).mp (u'.symm ▸ u),_,
      (U.in_nat m).mp (v'.symm ▸ q),rfl⟩
  rintro ⟨z,u,v,q,rfl⟩
  obtain ⟨l,m⟩ := h.pair (pair_ok _ _)
  exact ⟨_,(U.upper_mem k l).mpr u,_,(U.in_nat m).mpr q,
    (U.inv.paired U.matchUp.toCondensed U.care h l m).mpr rfl⟩

theorem lower_compare (k : U.Below b) (q : U.PriorRows b i)
    (h : Inside U.B x) (t : Inside U.B y) (u : Stronger P U.r p) :
    Lower U.small b x y p ↔ Lower U.big (U.up b) (U.j x) (U.j y) U.r := by
  unfold Lower
  rw [U.earlier_key k h]
  refine and_congr_right ?_
  rintro ⟨z,a,j,l,rfl⟩
  have c := U.smaller k a
  obtain ⟨v,w⟩ := h.pair (pair_ok _ _)
  have e := (U.inv.paired U.matchUp.toCondensed U.care h v w).mpr rfl
  have r := q z j (.inl c) l ((lex_pair _ _).mpr (.inl a)) y t _ u
  rw [U.at_old c] at r
  rw [e,U.omega_fix l]
  exact r

theorem same_compare (k : U.Below b) (m : Here i) (q : U.PriorRows b i)
    (h : Inside U.B x) (t : Inside U.B y) (u : Stronger P U.r p) :
    Same U.small b i x y p ↔ Same U.big (U.up b) i (U.j x) (U.j y) U.r := by
  rw [same_iff,same_iff]
  have e := U.inv.member U.matchUp.toCondensed h (U.count_here m)
  rw [U.omega_fix m] at e
  rw [e]
  refine and_congr_right ?_
  intro a
  have l : Here x := (ordinal_ord _).1 _ m _ a
  rw [U.omega_fix l]
  exact q _ _ k l (rows_at a) y t _ u

theorem signal_compare (k : U.Below b) (m : Here i) (q : U.PriorRows b i)
    (h : Inside U.B x) (t : Inside U.B y) (u : Stronger P U.r p) (n : ℕ) :
    Signals W K G U.small b i n x y p ↔
      BoundedSymbols W K A G U.big (U.up b) i n (U.j x) (U.j y) U.r := by
  rw [U.bound_signal k m h t n]
  rcases n with _|(_|(_|(_|n)))
  · exact U.observed h u
  · exact (U.in_set U.gauge.subset h).symm
  · exact U.lower_compare k q h t u
  · exact U.same_compare k m q h t u
  exact (U.arithmetic h t n).symm

#print axioms signal_compare
end GapStudy.ThreeSort.Local.Obj.Span
