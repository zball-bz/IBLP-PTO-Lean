import ZThree.Span

/-! The extended map on endpoints. The extra point is a genuine
position on both sides, not a member of its own stage. -/
namespace GapStudy.ThreeSort.Local.Obj.Span
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A S : Space D} {P G a p b x y i : Obj D} {φ : Query}
    (U : Span W K A P G φ)

theorem sub_upper (h : U.Below b) : W.has b :=
  h.elim (Scope.down U.matchUp.upper) (fun e => e.symm ▸ U.matchUp.upper)

theorem target_upper (h : U.Below b) : W.has (U.up b) :=
  (U.upper_lt h).elim (Scope.down U.panel.upper) (fun e => e.symm ▸ U.panel.upper)

theorem upper_order (h : U.Below b) (k : Inside U.B x) :
    before (U.j x) (U.up b) ↔ before x b := by
  rcases h with h|rfl
  · rw [U.at_old h]
    exact U.inv.order U.matchUp.toCondensed k ((mem_ordinal _ _).mp h).1
  rw [U.at_top,before_ordinal,before_ordinal]
  exact iff_of_true (U.inv.large U.matchUp.toCondensed k) k

theorem upper_mem (h : U.Below b) (k : Inside U.B x) :
    mem (U.j x) (U.up b) ↔ mem x b := by
  rcases h with h|rfl
  · rw [U.at_old h]
    exact U.inv.member U.matchUp.toCondensed k ((mem_ordinal _ _).mp h).1
  rw [U.at_top,mem_ordinal,mem_ordinal,and_iff_right k,
    and_iff_right (U.inv.large U.matchUp.toCondensed k)]
  exact U.inv.ord_iff U.matchUp.toCondensed k

theorem observed (m : Inside U.B x) (v : Stronger P U.r p) :
    Position W K x p ↔ Position W K (U.j x) U.r := by
  rw [U.matchUp.transfer U.inv m]
  by_cases o : Ordinal x
  · have h := (mem_ordinal _ _).mpr ⟨m,o⟩
    refine U.force.position_decided v.1 v.2 ?_
    rw [U.matchUp.cutoff]
    exact (mem_adj _ _ _).mpr (.inl h)
  exact iff_of_false (fun t => o t.ordinal) (fun t => o t.ordinal)

theorem observed_endpoint (h : U.Below b) (v : Stronger P U.r p) :
    Position W K b p ↔ Position W K (U.up b) U.r := by
  rcases h with h|rfl
  · rw [U.at_old h]
    exact U.observed ((mem_ordinal _ _).mp h).1 v
  rw [U.at_top]
  exact iff_of_true (position_keep _ _ _ _ _ U.top_valid U.matchUp.top _ v)
    (.inl (.inr U.panel.high))

theorem arithmetic (u : Inside U.B x) (v : Inside U.B y) (n : ℕ) :
    Clock.Arithmetic n (U.j x) (U.j y) ↔ Clock.Arithmetic n x y := by
  have e (i) (x) (h : Inside U.B x) : natObj D i=U.j x ↔ natObj D i=x := by
    have a := nat_mem D i
    exact (show natObj D i=U.j x ↔ U.j (natObj D i)=U.j x from by rw [U.omega_fix a]).trans
      (U.inv.inject (U.count_here a) h)
  exact exists_congr fun i => exists_congr fun j =>
    and_congr (e i _ u) (and_congr (e j _ v) Iff.rfl)

theorem rank (h : U.Below b) (v : Here i) : InRank A (U.up b) i :=
  ⟨U.upper_lt h,v⟩

include U in
theorem named_slot (h : Here i) : Inside A i :=
  U.matchUp.inside (U.count_named h)

theorem bound_signal (h : U.Below b) (v : Here i) (u : Inside U.B x)
    (w : Inside U.B y) (n : ℕ) :
    BoundedSymbols W K A G U.big (U.up b) i n (U.j x) (U.j y) U.r ↔
      Clock.Signals W K G U.big (U.up b) i n (U.j x) (U.j y) U.r :=
  ⟨fun h => h.2.2.2,fun t => ⟨U.rank h v,
    (mem_level _ _).mpr (U.inv.large U.matchUp.toCondensed u),
    (mem_level _ _).mpr (U.inv.large U.matchUp.toCondensed w),t⟩⟩

#print axioms observed_endpoint
#print axioms upper_order
end GapStudy.ThreeSort.Local.Obj.Span
