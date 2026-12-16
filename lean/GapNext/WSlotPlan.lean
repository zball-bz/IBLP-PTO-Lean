/-
Adapted from OneYTruth/BareGap/SlotPlan.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.WGeneration

/-! A history plan on the restricted address type. The three internal budget levels belong to the same block. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Limit H} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

namespace Model
variable (B : Model H b S P) {i j : Slot H k b} {x : S.Obj}
include B

def NextRows (B : Model H b S P) : Prop :=
  ∀ i : Slot H k b, ∀ d t, Truth.RowTest P (B.level i) d t →
    Levels.Def P (Truth.tests P) (B.level i.next) (B.level i) d t

noncomputable def coord (x : S.Obj) : Slot H k b := by
  letI : Nonempty (Slot H k b) := ⟨B.zero⟩
  exact Function.invFun B.idx x

noncomputable def L (x : S.Obj) := B.level (B.coord x)

@[simp] theorem coord_idx (i : Slot H k b) : B.coord (B.idx i) = i := by
  letI : Nonempty (Slot H k b) := ⟨B.zero⟩
  exact Function.leftInverse_invFun B.idx.injective i

@[simp] theorem L_idx (i : Slot H k b) : B.L (B.idx i) = B.level i := by simp [L]

theorem idx_mem : Mem P (B.idx j) (B.idx i) ↔ j < i := by
  rw [B.below]
  simp

theorem before_iff : Levels.Before P x (B.idx i) ↔
    ∃ j, x = B.idx j ∧ j.next = i := by
  constructor
  · intro h
    obtain ⟨j,l,rfl⟩ := (B.below _ _).mp h.1
    refine ⟨_,rfl,(Slot.le_next l).eq_of_not_lt ?_⟩
    intro m
    have t := j.lt_next
    rcases h.2 _ (B.idx_mem.mpr m) with r|r
    · exact t.asymm (B.idx_mem.mp r)
    exact t.ne (B.idx.injective r).symm
  rintro ⟨j,rfl,rfl⟩
  refine ⟨B.idx_mem.mpr (j.lt_next),?_⟩
  intro u m
  obtain ⟨y,l,rfl⟩ := (B.below _ _).mp m
  exact ((j.next_iff _).mp l).lt_or_eq.imp B.idx_mem.mpr (congrArg B.idx)

theorem stays (h : ¬∃ z, Levels.Before P z (B.idx i)) :
    ∀ j, j < i → j.next < i := by
  intro j l
  exact (Slot.le_next l).lt_of_ne fun e => h ⟨_,B.before_iff.mpr ⟨j,rfl,e⟩⟩

theorem equation (r : B.NextRows) (i : Slot H k b) : Equation P B.L (B.idx i) := by
  constructor
  · intro v z m
    rw [B.L_idx] at m
    have no : ∀ j, j < i → False := fun _ l => v _ (B.idx_mem.mpr l)
    obtain ⟨j,l,_⟩ := (B.continuous i (fun j h => (no j h).elim) _).mp m
    exact no j l
  · intro h x
    rw [B.L_idx,B.continuous i (B.stays h.2)]
    constructor
    · rintro ⟨j,l,m⟩
      exact ⟨_,B.idx_mem.mpr l,by rwa [B.L_idx]⟩
    rintro ⟨z,m,p⟩
    obtain ⟨j,l,rfl⟩ := (B.below _ _).mp m
    exact ⟨_,l,by rwa [B.L_idx] at p⟩
  intro z h d t hr
  obtain ⟨j,rfl,rfl⟩ := B.before_iff.mp h
  rw [B.L_idx] at hr
  rw [B.L_idx,B.L_idx]
  exact r _ _ _ hr

theorem openAt (i : Slot H k b) (h : ∀ j, j < i → j.next < i) :
    OpenAt P B.level Slot.next i := ⟨fun x => (B.continuous _ h x).mp,h⟩

theorem plan (r : B.NextRows) : Plan B.head B.level Slot.next (Set.range B.idx) B.L
    (Slot.low ∘ B.coord) (Slot.middle ∘ B.coord) (Slot.high ∘ B.coord) := by
  refine ⟨B.tower,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rintro _ ⟨i,rfl⟩
  · exact B.ordinal _
  · exact B.equation r _
  all_goals simp only [Function.comp_apply,coord_idx,L_idx]
  · exact B.openAt _ i.low_open
  · exact B.openAt _ i.middle_open
  · exact B.openAt _ i.high_open
  · exact ⟨i.low_middle,i.middle_high⟩
  · rw [← B.omega_eq]
    exact B.number_at (show B.omega < i.low from omega_before H i.val)
  · exact B.number_at (show i < i.low from before_start H i.val)
  · exact B.level_at (show i < i.low from before_start H i.val)
  intro x m
  obtain ⟨j,l,rfl⟩ := (B.below _ _).mp m
  rw [B.coord_idx]
  exact ⟨⟨j,rfl⟩,(finish_lt_start H (show j.val < i.val from l)).le⟩

def Has (i : Slot H k b) :=
  ∃ g, Mem P g (B.level i.high) ∧ Runs P (B.idx i) g (B.level i)

theorem address (i : Slot H k b) : Present P B.level B.L (Slot.high ∘ B.coord)
    (B.idx i) ↔ B.Has i := by simp only [Present,Has,Function.comp_apply,coord_idx,L_idx]

theorem step (r : B.NextRows) (i : Slot H k b) (h : ∀ j, j < i → B.Has j) : B.Has i := by
  apply (B.address i).mp
  apply (B.plan r).step ⟨_,rfl⟩
  intro x m _
  obtain ⟨j,l,rfl⟩ := (B.below _ _).mp m
  exact (B.address j).mpr (h _ l)


end Model
#print axioms Model.step

end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

