import GapNext.WReadAt

/-! Induction by least missing chart. Every represented second-block ordinal
comes with an actual internal ordinal-addition certificate in this same quotient. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
open BoundedDef Bare Bare.Reglue
open Windowed.Words (slot slot_lt slot_inj slot_member)
variable {b : Limit H}
    {S : Names.System (Index H 0) (Symbol H 0)} {P : ℕ → S.Obj → S.Obj → Prop}
    {C : Coding H P}
namespace Model
variable (M : Model H b S P) (q : HeadClock.Model.Query S C)
    (D : Copy C M.head) {i j : Slot H 0 b} {x y z : S.Obj}

variable {c : Live H b (blockEnd H 0)} (e : M.level ⟨_,c⟩ = M.head.carrier)
include q e
theorem ready (i : Slot H 0 b) : M.Ready D i := by
  by_contra n
  obtain ⟨j,u,v⟩ := least_slot (Q:=fun j => ¬ M.Ready D j)
    (fun j h => (M.ready_def q D j h).neg) ⟨i,n⟩
  have nz : j.lead ≠ zNum H := fun a => u (.inl a)
  have room := M.room_before q D e nz
  have before : j < j.low := before_start H _
  have upper : j.low < j.high := j.low_middle.trans j.middle_high
  have up := M.tower.nested _ _ upper.le
  have d := M.number_at before
  have closed := ((M.tower.space (i := j.low)
    ⟨fun x => (M.continuous _ j.low_open x).mp,j.low_open⟩).room M.head).closed M.head
  have prev : ∀ a, a < j → M.ChartIn D a (M.level j.low) := by
    intro a l
    rcases (show M.Ready D a from not_not.mp (v a l)) with h|h
    · obtain ⟨g,m,s⟩ := M.chart_old q D h
      exact ⟨g,room.2.1 _ m,s⟩
    obtain ⟨_,_,_,_,g,m,s⟩ := h
    have lt : a.high < j.low := finish_lt_start H (show a.val < j.val from l)
    exact ⟨g,M.tower.nested _ _ lt.le _ m,s⟩
  obtain ⟨g,m,s⟩ := M.extend_chart q D (M.tower.step j.low) room d closed prev
  have w := room.1 _ room.2.2 _ (M.tag_old D j)
  have a := room.1 _ room.2.2 _ (M.position_old q D j)
  exact u (.inr ⟨⟨(M.tower.step _).tr,fun _ p => up _ (room.2.1 _ p),up _ room.2.2⟩,
    up _ w,up _ a,up _ d,g,M.tower.nested _ _ (Slot.le_next upper) _ m,s⟩)

theorem coordinates (i : Slot H 0 b) :
    Pos M.head (M.tag D i) (M.position i) (M.idx i) := by
  rcases M.ready q D e i with u|u
  · exact M.chart_pos q D (M.chart_old q D u)
  exact M.chart_pos q D u.2.2.2.2

omit q e in
theorem one_tag {i : Slot H 0 b} (h : i.lead = bump H (zNum H)) :
    Check.NatAt P 1 (M.tag D i) := by
  unfold tag
  rw [h]
  refine ⟨_,?_,Words.slot_next D (zNum H)⟩
  intro x m
  obtain ⟨_,_,v⟩ := slot_member D (n:=zNum H) m
  exact below_zero _ v

include D in
theorem plus {i : Slot H 0 b} (h : i.lead = bump H (zNum H)) :
    Thin.Index.Plus P M.head.height (M.position i) (M.idx i) :=
  (GapStudy.RealGap.pos_sum M.head (M.one_tag D h) (M.position_old q D i)).mp
    (M.coordinates q D e i)

theorem sum_at (a : O H) (l : a < b.val) :
    Thin.Index.Plus P M.head.height (D.e (obj H a)).val (M.idx (Slot.second H b a l)) := by
  rw [←M.agree q D a]
  exact M.plus q D e (i:=Slot.second H b a l) rfl

theorem classify (o : Head.Ord P x) : Mem P x M.head.height ∨
    ∃ a : O H, a < b.val ∧ Thin.Index.Plus P M.head.height (D.e (obj H a)).val x := by
  obtain ⟨i,rfl⟩ := (M.ordinal_iff _).mp o
  rcases i.old_or_late with v|⟨v,t⟩
  · have l : i=M.base i.tail := Subtype.ext (Slot.old v)
    exact .inl ((M.heights_iff q D _).mpr ⟨i.tail,congrArg M.idx l.symm⟩)
  right
  refine ⟨i.tail,t,?_⟩
  rw [←M.agree q D i.tail]
  exact M.plus q D e v

#print axioms ready
#print axioms sum_at
#print axioms classify
end Model
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

