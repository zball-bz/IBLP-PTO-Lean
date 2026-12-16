import ZThree.Signals

/-! Uniform complexity of primitive forcing names, including the
variable ordinal upper endpoint. The history is still a free input.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D}
    {X : Type} {τ : Input D X} {x y g b i p : X → Obj D}

structure Gauge (W : Scope D) (K : Space D) (P G : Obj D) : Prop where
  force : Forcing W K P
  ground : W.has G
  subset : Sub G (omegaObj D)

namespace Gauge
variable (H : Gauge W K P G)
include H

theorem numbers : Numerical W := H.force.data.numbers
theorem rules : Rules W 1 := H.force.data.schemas.rules 1 le_rfl
theorem schemas : Schemas W 1 := H.force.data.schemas

theorem position_delta (a : Mark W τ x) (m : Mark W τ p) :
    Delta W 1 τ (fun w => Position W K (x w) (p w)) := by
  have d := H.force.data
  have s := H.rules
  have k := Mark.const (τ:=τ) d.first.1
  have e := Mark.const (τ:=τ) (H.force.bits_mem true)
  have low : Plain W τ (fun w => mem (x w) (ordinal K) ∧ Admits (x w) ∧ At (p w) (x w) (bit D true)) :=
    (Plain.mem a k).and
      (((limit_plain a).and (Plain.mem (Mark.const d.numbers.omega) a)).and (Plain.entry m a e))
  exact (((Plain.eq a k).delta _).or s (high_delta d a)).or s (low.delta _)

theorem signal_delta (n : ℕ)
    (c : Mark W τ g) (t : Mark W τ b) (v : Mark W τ i)
    (l : Mark W τ x) (q : Mark W τ y) (m : Mark W τ p) :
    Delta W 1 τ (fun w => Clock.Signals W K G (g w) (b w) (i w) n (x w) (y w) (p w)) := by
  rcases n with _|(_|(_|(_|n)))
  · exact H.position_delta l m
  · exact (Plain.mem l (Mark.const H.ground)).delta _
  · exact (Clock.lower_test H.numbers c t l q m).delta _
  · exact (Clock.same_test c t v l q m).delta _
  exact (Clock.arithmetic_test H.numbers n l q).delta _

theorem signal_bounded (g b i : Obj D) (u : W.has g) (t : W.has b) (v : W.has i)
    (n : ℕ) (h : n≠0) :
    LocalTriple W (Clock.Signals W K G g b i n) := by
  intro X τ x y p l q m
  rcases n with _|(_|(_|(_|n)))
  · contradiction
  · exact Plain.mem l (Mark.const H.ground)
  · exact Clock.lower_test H.numbers (Mark.const u) (Mark.const t) l q m
  · exact Clock.same_test (Mark.const u) (Mark.const t) (Mark.const v) l q m
  exact Clock.arithmetic_test H.numbers n l q

end Gauge

theorem Arena.gauge {r : ℕ} (e : Arena W K r) (d : Forcing W K P) : Gauge W K P e.G :=
  ⟨d,e.rule.set,fun _ m => e.rule.numbers m⟩

#print axioms Gauge.signal_delta
end GapStudy.ThreeSort.Local.Obj
