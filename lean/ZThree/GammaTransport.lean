import ZThree.SpanTest

/-! The transported table equals the table actually recomputed
at the smaller endpoint. This is an internal induction on the
entire product clock, including nonstandard numerical slots.
-/
namespace GapStudy.ThreeSort.Local.Obj.Span
open Space Function Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A S T : Space D} {P G p b x i : Obj D} {φ ψ : Query}
    (U : Span W K A P G φ)

def Ready (U : Span W K A P G φ) := Decisions W K A P G U.big φ U.t U.q

theorem compare_all (d : U.Ready) :
    ∀ k, mem k (Clock (ordinal U.B)) → U.Check k := by
  have h := U.matchUp.upper
  have t := U.gauge.numbers
  refine (clock_well t h).induct (Scope.product (Scope.adj h h) t.omega) U.comparison_slice ?_
  intro k e ih b _ i _ eq
  subst k
  obtain ⟨a,h⟩ := mem_clock.mp e
  refine U.local_step d a h ?_
  intro c j u l r
  exact ih _ (mem_clock.mpr ⟨u,l⟩) r _ (before_pair _ _).1 _ (before_pair _ _).2 rfl

theorem prior (d : U.Ready) (b i : Obj D) : U.PriorRows b i := by
  intro v j u l _
  exact U.compare_all d _ (mem_clock.mpr ⟨u,l⟩) _ (before_pair _ _).1 _
    (before_pair _ _).2 rfl

theorem true_compare (d : U.Ready) (h : U.Below b) (m : Here i)
    (v : Inside U.B x) (s : Stronger P U.r p) :
    Gamma W K P G φ b i x p ↔ Gamma W K P G φ (U.up b) i (U.j x) U.r := by
  have t := U.local_step d h m (U.prior d b i)
  rw [gamma_read U.gauge (U.sub_upper h) (U.ord h) U.smallStored U.smallRows
    (ordinal_ord U.B) h m,
    gamma_read U.gauge (U.target_upper h) (U.up_ord h) U.panel.stored U.panel.rows
      (ordinal_ord A) (U.upper_lt h) m]
  exact t x v p s

theorem top_gamma (d : U.Ready) (m : Here i)
    (v : Inside U.B x) (s : Stronger P U.r p) :
    Gamma W K P G φ (ordinal U.B) i x p ↔ Gamma W K P G φ (ordinal A) i (U.j x) U.r := by
  have q := U.true_compare d (.inr rfl) m v s
  rwa [U.at_top] at q

theorem local_gamma (d : U.Ready) (h : mem b (ordinal U.B)) (m : Here i)
    (v : Inside U.B x) (s : Stronger P U.r p) :
    Gamma W K P G φ b i x p ↔ Gamma W K P G φ (U.j b) i (U.j x) U.r := by
  have q := U.true_compare d (.inl h) m v s
  rwa [U.at_old h] at q

theorem compare_other (d : U.Ready) (q : Decisions W K A P G U.big ψ U.t U.q)
    (h : U.Below b) (m : Here i) (v : Inside U.B x) (s : Stronger P U.r p)
    (e : ordinal S=b) (l : ordinal T=U.up b) :
    ψ.Force P (level S) (Signals W K G U.small b i) (inputs i x) p ↔
    ψ.Force P (level T) (Signals W K G U.big (U.up b) i) (inputs i (U.j x)) U.r :=
  U.query_compare h m (U.prior d b i) v s q e l

#print axioms compare_all
#print axioms true_compare
#print axioms compare_other
end GapStudy.ThreeSort.Local.Obj.Span
