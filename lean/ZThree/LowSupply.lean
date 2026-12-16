import ZThree.Ferry

/-! Low supplies and transport across the first uncountable
position, uniformly for the actual recursively computed values of
a fixed rank equation. No slot cutoff is needed in these two
conclusions. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A : Space D} {P G a p b i x : Obj D} {φ : Query}

namespace Gauge
variable (H : Gauge W K P G)
include H

theorem low_supply (φ : Query) (ps : List Query)
    (w : W.has a) (c : Countable W a) (m : Sub a (level K)) (k : mem p P) :
    ∃ L, counts D < L ∧ L < K ∧ Sub a (level L) ∧
      ∃ q, Stronger P p q ∧ Position W K (ordinal L) q ∧
      ∀ ψ ∈ ps, ∀ i, Here i → ReflectAt W K P G φ ψ L K id i q := by
  obtain ⟨A,u,h,e⟩ := high_cover H.force.data H.force.data.first.1
  have l : Sub a (level A) := fun _ r => (mem_level _ _).mpr
    (((mem_level _ _).mp (m _ r)).up (inside_ordinal.mp e).1)
  obtain ⟨U,v,s,d⟩ := Span.suitable H u h φ w l c k ps
  have j := U.matchUp
  have z := j.transfer U.inv (inside_ordinal.mpr j.ltB)
  rw [j.toAlignedHull.critical U.inv] at z
  exact ⟨U.L,j.highL,Height.Lt.trans j.ltB j.smallB,U.low_parameters m v,
    _,s,z.mp (.inl (.inl rfl)),fun _ t _ => U.reflect_critical d t⟩

theorem crossing (h : W.has (ordinal A)) (v : High W K (ordinal A))
    (m : mem p P) (q : Gamma W K P G φ (ordinal A) i x p)
    (w : W.has a) (t : Countable W a) (l : Sub a (level A)) (ps : List Query) :
    ∃ U : Span W K A P G φ, Sub a U.t ∧ Stronger P p U.r ∧ U.Checked ps ∧
      mem x U.t ∧ Gamma W K P G φ (ordinal U.B) i (U.f x) U.r ∧
      Ferry W K P G φ ps U.L U.B A U.j U.r ∧
      ∀ S, U.L ≤ S → S < U.B → ∀ r, Stronger P U.r r → Position W K (ordinal S) r →
        ∃ T, T < A ∧ U.j (ordinal S)=ordinal T ∧ FixedPos W K (ordinal T) ∧
          Ferry W K P G φ ps U.L S T U.j U.r := by
  have x' : mem x (level A) := by
    obtain ⟨_,k,g,_,d,e⟩ := q
    exact (level_order _ _).mpr (((d.evaluates (.inr rfl) k).mp e).1)
  have y := Scope.down (Scope.lower_level h) x'
  have c := countable_adj H.numbers H.schemas w y t
  have a' : Sub (adj a x) (level A) := by
    intro z v
    exact ((mem_adj _ _ _).mp v).elim (l _) (fun e => e.symm ▸ x')
  obtain ⟨U,k,s,d⟩ := Span.suitable H h v φ (Scope.adj w y) a' c m ps
  have u := k _ ((mem_adj _ _ _).mpr (.inr rfl))
  exact ⟨U,fun _ m => k _ ((mem_adj _ _ _).mpr (.inl m)),s,d,u,
    U.move_top d q.2.1 u s m q,U.ferry_top d,fun _ a b _ t => U.ferry_at d a b t⟩

end Gauge
#print axioms Gauge.low_supply
#print axioms Gauge.crossing
end GapStudy.ThreeSort.Local.Obj
