import PanelA.Normalize

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v i k : A.N}

theorem inactive_std {s i : ℕ} (h : ¬on genuine s i) :
    item genuine (clean s) i=0 := by
  rw [clean_item]
  split
  · have d : (item genuine s i).unpair.1=0 := of_not_not h
    simp only [cleanAt,compact,d,if_true]
  rfl

theorem inactive (A : World) : ∀ s i, Normalize A s → ¬on A s i → slot A s i=0 := by
  apply Arith.transfer (P:=fun A => ∀ s i, Normalize A s → ¬on A s i → slot A s i=0)
  · route_form
  intro s i z h
  have a := inactive_std h
  rw [Normalize,clean_std] at z
  rw [z] at a
  rw [slot,node,a];rfl

theorem Identical.same_slot (h : Identical A s t i) (a : Normalize A s) (b : Normalize A t) :
    Moves.slot A s i=Moves.slot A t i := by
  by_cases p : Moves.on A s i
  · exact h.slot p
  rw [inactive A _ _ a p,inactive A _ _ b (mt h.on.mpr p)]

theorem Identical.silent (a : ¬Moves.on A s i) (b : ¬Moves.on A t i) : Identical A s t i :=
  ⟨iff_of_false a b,fun h => (a h).elim,fun h => (a h).elim,fun h => (a h).elim,fun h => (a h).elim⟩

theorem Step.common (a : Step A s k u t) (b : Step A s k u v)
    (l : i<φ A k (P A k)) : Identical A t v i :=
  (a.low _ l).symm.trans (b.low _ l)

theorem widths {j} (a : raw A t=raw A v) : width A k s t j=width A k s v j := by
  unfold width midLen mid
  rw [a]

theorem width_cold {j} (e : ¬hot A s j) : width A k s t j=0 := if_neg e
theorem width_hot {j} (e : hot A s j) :
    width A k s t j=midLen A k s t (rho A s j) := if_pos e

theorem Track.raw_eq (a : Track A k s t) (b : Track A k s v) : Moves.raw A t=Moves.raw A v :=
  a.raw.trans b.raw.symm
theorem Track.tip_eq (a : Track A k s t) (b : Track A k s v) : Moves.tip A t=Moves.tip A v := by
  rw [a.tip,b.tip,widths (a.raw_eq b)]

theorem Track.icon (a : Track A k s t) (h : on A s i) : Icon A s t i (φ A k i) := by
  rcases lt_or_ge i (P A k) with r|r
  · exact a.low.point _ h r
  exact a.high _ h r

theorem Track.present (a : Track A k s t) {j} (n : on A s i) (l : P A k ≤ i)
    (h : j≤width A k s t i) : on A t (φ A k i+j) := by
  by_cases b : hot A s i
  · exact (a.pass _ n l b).on _ h
  rw [width_cold b] at h
  rw [le_antisymm h (zero_bound A j),add_zero]
  exact (a.high _ n l).marked

theorem Track.distance (a : Track A k s t) (n : on A s i) (l : P A k ≤ i) :
    width A k s t i≤len A (pad A k i) := by
  by_cases b : hot A s i
  · exact ((a.pass _ n l b).wide).elim (fun h => h.trans_le (zero_bound A _)) (fun h => h.le)
  rw [width_cold b]
  exact zero_bound _ _

#print axioms inactive

end
end GapStudy.ThreeSort.Local.Arith.Moves
