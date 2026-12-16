/-
Adapted from OneYTruth/BareGap/Slots.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.WInterior

/-! The interval of active addresses is successor closed. Stages and the ordinal trace are indexed by this subtype, never by its missing endpoint. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Limit H} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

open Presented
abbrev Slot (H : HeadData V) (k : ℕ) (b : Limit H) :=
  {i : Index H k // Live H b i}

namespace Slot
variable (i : Slot H k b)
noncomputable def next : Slot H k b := ⟨advance H i.val,i.property.succ⟩
noncomputable def low : Slot H k b := ⟨start H i.val,i.property.low⟩
noncomputable def middle : Slot H k b := ⟨table H i.val,i.property.middle⟩
noncomputable def high : Slot H k b := ⟨finish H i.val,i.property.high⟩

theorem lt_next : i < i.next := advance_gt H _
theorem le_next {i j : Slot H k b} (l : i < j) : i.next ≤ j :=
  advance_le H (show i.val < j.val from l)
theorem next_iff (j : Slot H k b) : j < i.next ↔ j ≤ i :=
  index_trichotomy H _ _
end Slot

namespace Model
variable (M : Model H b S P) {i j : Slot H k b} {x : S.Obj}
noncomputable def omega (_M : Model H b S P) : Slot H k b := ⟨omegaIndex H k,.inl rfl⟩
noncomputable def zero : Slot H k b := ⟨beginIndex H k,M.rows.zero⟩
include M

theorem level_exists (i : Slot H k b) :
    ∃ y ∈ S.level i.next.val, Shows P y (S.level i.val) := by
  obtain ⟨u,s⟩ := M.seed
  rcases (begin_le H i.val).lt_or_eq with l|l
  · exact M.rows.make i.property (advance_gt H _) ⟨_,u,s.trans_lt l,rfl⟩
  refine ⟨S.name u,⟨u,(s.trans l).trans_lt (advance_gt H _),rfl⟩,fun z => ?_⟩
  rw [M.rows.member]
  refine ⟨fun m => (s.trans l) ▸ S.earlier m,?_⟩
  rintro ⟨v,p,_⟩
  exact ((begin_le H _).not_gt (p.trans_eq l.symm)).elim

noncomputable def level (i : Slot H k b) := (M.level_exists i).choose
theorem level_mem (i : Slot H k b) : M.level i ∈ S.level i.next.val :=
  (M.level_exists i).choose_spec.1
theorem level_show (i : Slot H k b) : Shows P (M.level i) (S.level i.val) :=
  (M.level_exists i).choose_spec.2

theorem level_at (l : i < j) : Mem P (M.level i) (M.level j) :=
  (M.level_show j _).mpr (S.nested (Slot.le_next l) (M.level_mem i))

theorem tower : Tower P M.level Slot.next where
  nested i j l _ m := (M.level_show j _).mpr (S.nested l ((M.level_show i _).mp m))
  step i := M.rows.step i.property (advance_gt H i.val) (M.level_show i) (M.level_show i.next)

theorem continuous (i : Slot H k b) (s : ∀ j, j < i → j.next < i) (x : S.Obj) :
    Mem P x (M.level i) ↔ ∃ j, j < i ∧ Mem P x (M.level j) := by
  constructor
  · intro m
    obtain ⟨u,l,rfl⟩ := (M.level_show i _).mp m
    let j : Slot H k b := ⟨_,i.property.down l.le⟩
    exact ⟨j.next,s j l,(M.level_show _ _).mpr ⟨u,advance_gt H _,rfl⟩⟩
  exact fun ⟨_,l,m⟩ => M.tower.nested _ _ l.le _ m

theorem idx_exists (i : Slot H k b) :
    ∃ u, Mem P u (M.level i.next) ∧ Trace P (M.level i) u :=
  trace_exists (M.tower.step i) (M.level_at i.lt_next)

noncomputable def number (i : Slot H k b) := (M.idx_exists i).choose

theorem trace (i : Slot H k b) : Trace P (M.level i) (M.number i) :=
  (M.idx_exists i).choose_spec.2

theorem number_at (l : i < j) : Mem P (M.number i) (M.level j) :=
  M.tower.nested _ _ (Slot.le_next l) _ (M.idx_exists i).choose_spec.1

theorem number_born (i : Slot H k b) : S.Born (M.number i) i.val := by
  have out : M.number i ∉ S.level i.val := fun m =>
    (M.trace i).out M.head (M.tower.step i).tr ((M.level_show _ _).mpr m)
  obtain ⟨u,l,e⟩ := (M.level_show _ _).mp (M.number_at i.lt_next)
  exact ⟨⟨u,e,((index_trichotomy H _ _).mp l).eq_of_not_lt
    (fun h => out ⟨_,h,e⟩)⟩,out⟩

theorem number_inj : Function.Injective M.number := by
  intro i j e
  apply Subtype.ext
  apply S.born_unique (M.number_born i)
  rw [e]
  exact M.number_born j

noncomputable def idx : Slot H k b ↪ S.Obj := ⟨M.number,M.number_inj⟩

theorem birth (x : S.Obj) : ∃ i : Slot H k b, S.Born x i.val := by
  obtain ⟨i,t⟩ := S.born_exists M.rows.least x
  obtain ⟨j,h,m⟩ := M.rows.cover x
  exact ⟨⟨i,h.down ((S.born_test t j).mp m).le⟩,t⟩
theorem ordinal_name (o : Head.Ord P x) (b : S.Born x i.val) : M.idx i = x := by
  apply (M.trace i).born M.head (M.tower.step i).tr o
  · intro z m
    obtain ⟨u,rfl,e⟩ := b.1
    rw [M.rows.member] at m
    exact (M.level_show i _).mpr (e ▸ S.earlier m)
  exact fun m => b.2 ((M.level_show _ _).mp m)

theorem ordinal_iff (x : S.Obj) : Head.Ord P x ↔ ∃ i, M.idx i = x := by
  constructor
  · intro o
    obtain ⟨i,b⟩ := M.birth x
    exact ⟨i,M.ordinal_name o b⟩
  rintro ⟨i,rfl⟩
  exact (M.trace i).ord (M.tower.step i).tr

theorem below (i : Slot H k b) (x : S.Obj) :
    Mem P x (M.idx i) ↔ ∃ j, j < i ∧ M.idx j = x := by
  rw [show M.idx i = M.number i from rfl,M.trace i x,M.level_show i x]
  constructor
  · rintro ⟨m,o⟩
    obtain ⟨j,b⟩ := M.birth x
    exact ⟨j,(S.born_test b i).mp m,M.ordinal_name o b⟩
  rintro ⟨j,l,rfl⟩
  exact ⟨(S.born_test (M.number_born j) _).mpr l,(M.trace _).ord (M.tower.step _).tr⟩


end Model
#print axioms Model.below

end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

