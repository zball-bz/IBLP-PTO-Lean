import GapNext.WHeight

/-! On the one-dimensional clock the two address coordinates and both
old copies can be read uniformly, all the way up to the open endpoint. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}

open BoundedDef Bare Bare.Reglue
open Windowed.Words (slot slot_lt slot_inj slot_member)
variable {b : Limit H}
namespace Slot
variable (i j : Slot H 0 b)
def lead := (ofLex i.val).1
def tail := last H i.val
noncomputable def grid (H : HeadData V) (n : Num V) (v : O H) : Index H 0 :=
  toLex (n,toLex fun _ => v)

theorem digits_lt (s t : Index H 0) :
    s < t ↔ cast H (ofLex s).1 < cast H (ofLex t).1 ∨
    (ofLex s).1 = (ofLex t).1 ∧ last H s < last H t := by
  letI := numOrder H
  rw [Prod.Lex.lt_iff]
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨k,_,l⟩
    fin_cases k
    exact l
  exact fun l => ⟨0,fun _ h => (Fin.not_lt_zero _ h).elim,l⟩

theorem compare_lt : i < j ↔ cast H i.lead < cast H j.lead ∨
    (i.lead = j.lead ∧ i.tail < j.tail) := digits_lt i.val j.val

theorem old_or_late : i.lead = zNum H ∨ i.lead = bump H (zNum H) ∧ i.tail < b.val :=
  i.property

noncomputable def second (H : HeadData V) (b : Limit H) (x : O H) (l : x < b.val) :
    Slot H 0 b := ⟨grid H (bump H (zNum H)) x,.inr ⟨rfl,l⟩⟩

theorem old {s : Slot H 0 b} (l : s.lead = zNum H) : s.val = baseDigit H 0 s.tail := by
  apply ofLex.injective
  refine Prod.ext l (ofLex.injective ?_)
  funext i
  fin_cases i
  rfl

end Slot

variable {S : Names.System (Index H 0) (Symbol H 0)} {P : ℕ → S.Obj → S.Obj → Prop}
    {C : Coding H P}
namespace Model
variable (M : Model H b S P) (q : HeadClock.Model.Query S C)
    (D : Copy C M.head) {i j : Slot H 0 b} {x y z : S.Obj}
noncomputable def tag (i : Slot H 0 b) := slot D i.lead
noncomputable def position (i : Slot H 0 b) := M.idx (M.base i.tail)

theorem tag_old (i : Slot H 0 b) : Mem P (M.tag D i) M.head.height := by
  exact M.head.height_ord.1 _ (Canonical.omega_below M.head) _
    (Words.finite D i.lead M.head.omega M.head.least.1)

include q D in
theorem position_old (i : Slot H 0 b) : Mem P (M.position i) M.head.height :=
  (M.heights_iff q D _).mpr ⟨_,rfl⟩

theorem earlier (i j : Slot H 0 b) : i < j ↔
    Thin.Index.Before P (M.tag D i) (M.position i) (M.tag D j) (M.position j) := by
  have a : StrictMono M.base := fun _ _ e => base_lt H 0 e
  unfold tag position Thin.Index.Before
  rw [Slot.compare_lt,←slot_lt,M.idx_mem,a.lt_iff_lt,(slot_inj D).eq_iff]

include q in
theorem point_iff :
    Address P M.head.height (M.tag D i) (M.position i) x y ↔
      ∃ j, j < i ∧ M.tag D j = x ∧ M.position j = y := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨w,rfl⟩ := (M.heights_iff q D _).mp m
    have e : ∃ n, slot D n = x :=
      h.elim (fun p => (slot_member D p).imp fun _ a => a.1) fun a => ⟨_,a.1.symm⟩
    obtain ⟨n,rfl⟩ := e
    have l : Slot.grid H n w < i.val := by
      rw [Slot.digits_lt]
      rcases h with p|⟨p,t⟩
      · exact .inl ((slot_lt D _ _).mpr p)
      have d : StrictMono M.base := fun _ _ e => base_lt H 0 e
      exact .inr ⟨slot_inj D p,d.lt_iff_lt.mp (M.idx_mem.mp t)⟩
    exact ⟨⟨_,i.property.down l.le⟩,l,rfl,rfl⟩
  rintro ⟨j,l,rfl,rfl⟩
  exact ⟨M.position_old q D j,(M.earlier D j i).mp l⟩

#print axioms point_iff
end Model
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

