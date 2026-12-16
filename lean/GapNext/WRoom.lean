/-
Adapted from OneYTruth/BareGap/Room.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.WSlots

/-! Every internal address leaves room for a complete valuation table and a truth table inside its own block. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Limit H} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

namespace Slot
theorem low_open (i j : Slot H k b) (l : j < i.low) : j.next < i.low :=
  start_open H _ _ l
theorem middle_open (i j : Slot H k b) (l : j < i.middle) : j.next < i.middle :=
  table_open H _ _ l
theorem high_open (i j : Slot H k b) (l : j < i.high) : j.next < i.high :=
  finish_open H _ _ l
theorem low_middle (i : Slot H k b) : i.low < i.middle := start_lt_table H _
theorem middle_high (i : Slot H k b) : i.middle < i.high := table_lt_finish H _
end Slot

namespace Model
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable (M : Model H b S P) {i j : Slot H k b} {x : S.Obj}
include M

theorem vacant : Levels.Vacant P (M.idx M.zero) := by
  intro z m
  obtain ⟨j,l,_⟩ := (M.below _ _).mp m
  exact (begin_le H j.val).not_gt l

theorem next_succ (i : Slot H k b) : Check.Succ P (M.idx i) (M.idx i.next) := by
  intro z
  rw [M.below,M.below]
  constructor
  · rintro ⟨j,l,rfl⟩
    rcases (i.next_iff j |>.mp l).lt_or_eq with h|h
    · exact .inl ⟨_,h,rfl⟩
    exact .inr (congrArg M.idx h)
  rintro (⟨j,l,rfl⟩|rfl)
  · exact ⟨_,l.trans i.lt_next,rfl⟩
  exact ⟨_,i.lt_next,rfl⟩

theorem omega_inductive : Head.Inductive P (M.idx M.omega) := by
  refine ⟨⟨_,(M.below _ _).mpr ⟨M.zero,omega_gt_begin H k,rfl⟩,M.vacant⟩,?_⟩
  intro z m
  obtain ⟨i,l,rfl⟩ := (M.below _ _).mp m
  exact ⟨_,(M.below _ _).mpr ⟨i.next,low_open H i.val l,rfl⟩,M.next_succ _⟩

theorem ordinal (i : Slot H k b) : Head.Ord P (M.idx i) :=
  (M.ordinal_iff _).mpr ⟨i,rfl⟩

theorem omega_eq : M.idx M.omega = M.head.omega := by
  apply initial_eq M.head (M.ordinal _) (omega_sub M.head)
    (M.head.least.2 _ M.omega_inductive)
  intro h
  obtain ⟨x,l,e⟩ := (M.below _ _).mp h
  rcases low_pred H x.val l with p|⟨y,p⟩
  · obtain ⟨t,m,_⟩ := M.head.least.1.1
    have u : x = M.zero := Subtype.ext p
    subst x
    exact M.vacant _ (e.symm ▸ m)
  let j : Slot H k b := ⟨y,x.property.down ((advance_gt H y).trans_eq p.symm).le⟩
  have u : x = j.next := Subtype.ext p
  have s := M.next_succ j
  rw [← u,e] at s
  have t := (s _).mpr (.inr rfl)
  obtain ⟨z,m,q⟩ := M.head.least.1.2 _ t
  have u := Canonical.ext M.head _ _ fun v => (q v).trans (s v).symm
  exact irreflexive M.head _ (u ▸ m)

theorem cover_row (i : Slot H k b) :
    ∃ d t, Mem P d (M.level i.middle) ∧ Mem P t (M.level i.high) ∧
      Truth.RowTest P (M.level i) d t := by
  have step := M.tower.step i.low
  have closed := ((M.tower.space (i := i.low)
    ⟨fun x => (M.continuous _ i.low_open x).mp,i.low_open⟩).room M.head).closed M.head
  have w : Mem P M.head.omega (M.level i.low) := M.omega_eq ▸
    M.number_at (show M.omega < i.low from omega_before H _)
  have a := M.level_at (show i < i.low from before_start H _)
  obtain ⟨d,m,p⟩ := step.valuations M.head closed w a
  have r : OpenAt P M.level Slot.next i.middle :=
    ⟨fun x => (M.continuous _ i.middle_open x).mp,i.middle_open⟩
  have up := M.tower.nested _ _ i.low_middle.le
  have md := M.tower.nested _ _ (r.stays _ i.low_middle).le _ m
  obtain ⟨t,y,q⟩ := M.tower.truth M.head r (up _ w) (up _ a) md p
  exact ⟨d,t,md,M.tower.nested _ _ (Slot.le_next i.middle_high) _ y,q⟩

end Model
#print axioms Model.cover_row

end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

