import ZThree.SpanQuery

/-! The local comparison step uses the simultaneous decision
theorem for the actual equation and the previously compared ranks.
-/
namespace GapStudy.ThreeSort.Local.Obj.Span
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A S T : Space D} {P G a p b x y i : Obj D} {φ ψ : Query}
    (U : Span W K A P G φ)

theorem query_compare (k : U.Below b) (m : Here i) (q : U.PriorRows b i)
    (h : Inside U.B x) (u : Stronger P U.r p)
    (l : Decisions W K A P G U.big ψ U.t U.q)
    (e : ordinal S=b) (d : ordinal T=U.up b) :
    ψ.Force P (level S) (Signals W K G U.small b i) (inputs i x) p ↔
    ψ.Force P (level T) (Signals W K G U.big (U.up b) i) (inputs i (U.j x)) U.r := by
  have w : T ≤ A := by
    rcases U.upper_lt k with r|r
    · exact (ordinal_lt.mp (d.symm ▸ r)).1
    exact (ordinal_eq.mp (d.trans r)).1
  have t := U.panel.decided (x:=U.j x) l w
    (d.symm ▸ U.upper_named k) (U.count_named m) m (U.inv.into _ h)
    (U.inv.large U.matchUp.toCondensed h) U.matchUp.extension
  rw [d] at t
  exact (U.small_query k m q h u ψ e).trans t.symm

theorem local_step (l : Decisions W K A P G U.big φ U.t U.q)
    (k : U.Below b) (m : Here i) (q : U.PriorRows b i) : U.SameRow b i := by
  obtain ⟨S,e⟩ := all_ordinals (U.ord k)
  obtain ⟨T,d⟩ := all_ordinals (U.up_ord k)
  have a : W.has (ordinal S) := e.symm ▸ U.sub_upper k
  have t : W.has (ordinal T) := d.symm ▸ U.target_upper k
  intro x h p u
  have s := U.query_compare k m q h u l e d
  rw [U.smallRows.evaluates k m,U.panel.rows.evaluates (U.upper_lt k) m]
  rw [and_iff_right u.1,and_iff_right U.top_valid,
    body_at (Scope.lower_level a) (show PredSet b (level S) from e ▸ level_order S),
    body_at (Scope.lower_level t) (show PredSet (U.up b) (level T) from d ▸ level_order T)]
  exact and_congr (U.upper_order k h).symm (and_congr (U.observed_endpoint k u) s)

#print axioms local_step
end GapStudy.ThreeSort.Local.Obj.Span
