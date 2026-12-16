import ZThree.RankRegular

/-! A bounded simultaneous presentation of all legal row symbols
inside one supplied table. The indicator for high positions is
computed once on that set. No small stage is asked to recompute
the predicate of being high. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A S : Space D} {P G g b i x y z p : Obj D} {φ : Query}
    {X : Type} {τ : Input D X} {u v w e k : X → Obj D}

structure Panel (W : Scope D) (K A : Space D) (P G : Obj D) (φ : Query) (g z : Obj D)
    : Prop extends Gauge W K P G where
  upper : W.has (ordinal A)
  high : High W K (ordinal A)
  stored : W.has g
  rows : Clock.Table W K P G φ (ordinal A) g
  marks : W.has z
  fixed : ∀ x, mem x z ↔ mem x (level A) ∧ FixedPos W K x

theorem Gauge.panel (H : Gauge W K P G) (a : W.has (ordinal A))
    (l : High W K (ordinal A)) (φ : Query) : ∃ g z, Panel W K A P G φ g z := by
  obtain ⟨g,u,v⟩ := Clock.table H φ a (ordinal_ord _)
  obtain ⟨z,h,k⟩ := H.force.fixed_set (Scope.lower_level a)
  exact ⟨_,_,H,a,l,u,v,h,k⟩

def InRank (A : Space D) (b i : Obj D) :=
  (mem b (ordinal A) ∨ b=ordinal A) ∧ Here i

def BoundedSymbols (W : Scope D) (K A : Space D) (G g b i : Obj D) : Symbols D :=
  fun n x y p => InRank A b i ∧ mem x (level A) ∧ mem y (level A) ∧
    Clock.Signals W K G g b i n x y p

namespace Panel
variable (H : Panel W K A P G φ g z)
include H

theorem small : K < A := ((high_iff H.upper).mp H.high).2.1
theorem area : W.has (level A) := Scope.lower_level H.upper

theorem positions : Sub P (level A) := fun _ h =>
  (mem_level _ _).mpr ((H.force.inside h).up H.small.1)

theorem setup : Setting W (level A) (omegaObj D) :=
  stage_setting H.schemas H.numbers ((high_iff H.upper).mp H.high).1 H.area H.numbers.reservoir

theorem flag (a : Mark W τ u) (b : Mark W τ v) :
    Plain W τ (fun w => InRank A (u w) (v w)) :=
  ((Plain.mem a (Mark.const H.upper)).or (Plain.eq a (Mark.const H.upper))).and
    (Plain.mem b (Mark.const H.numbers.omega))

theorem position_low (a : Mark W τ u) (b : Mark W τ v) :
    Plain W τ (fun w => mem (u w) (level A) ∧ Position W K (u w) (v w)) := by
  have t := Plain.mem a (Mark.const H.area)
  have d := H.force.data
  have low : Plain W τ (fun w => mem (u w) (ordinal K) ∧ Admits (u w) ∧
      At (v w) (u w) (bit D true)) :=
    (Plain.mem a (Mark.const d.first.1)).and
      (((limit_plain a).and (Plain.mem (Mark.const H.numbers.omega) a)).and
        (Plain.entry b a (Mark.const (H.force.bits_mem true))))
  refine ((Plain.mem a (Mark.const H.marks)).or (t.and low)).congr ?_
  intro x
  rw [H.fixed,Position]
  tauto

theorem signal (n : ℕ) (a : Mark W τ u) (b : Mark W τ v) (c : Mark W τ w)
    (d : Mark W τ e) (l : Mark W τ k) :
    Plain W τ (fun x => BoundedSymbols W K A G g (u x) (v x) n (w x) (e x) (k x)) := by
  have t := H.flag a b
  have j := Plain.mem d (Mark.const H.area)
  refine t.and ?_
  rcases n with _|(_|(_|(_|n)))
  · exact ((H.position_low c l).and j).congr fun _ => by simp [Clock.Signals];tauto
  · exact (Plain.mem c (Mark.const H.area)).and (j.and (Plain.mem c (Mark.const H.ground)))
  · exact (Plain.mem c (Mark.const H.area)).and (j.and
      (Clock.lower_test H.numbers (Mark.const H.stored) a c d l))
  · exact (Plain.mem c (Mark.const H.area)).and (j.and
      (Clock.same_test (Mark.const H.stored) a b c d l))
  exact (Plain.mem c (Mark.const H.area)).and (j.and (Clock.arithmetic_test H.numbers n c d))

theorem regular (b i : Obj D) (n : ℕ) (x y : Obj D) :
    Regular P (BoundedSymbols W K A G g b i n x y) := by
  by_cases k : InRank A b i
  · have t := H.rows.signal_regular H.toGauge H.upper (ordinal_ord _)
      H.stored (mem_clock.mpr k) n x y
    exact (const_regular _ _).conj ((const_regular _ _).conj ((const_regular _ _).conj t))
  exact (const_regular _ False).congr fun _ _ => iff_of_false id fun h => k h.1

end Panel
#print axioms Panel.signal
#print axioms Panel.regular
end GapStudy.ThreeSort.Local.Obj
