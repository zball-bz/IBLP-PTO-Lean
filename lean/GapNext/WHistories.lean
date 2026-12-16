/-
Adapted from OneYTruth/BareGap/Histories.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.WAssembly

/-! Compatibility of the old rows with the restricted level construction and histories throughout the blocks. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Limit H} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

open NameEval NameEval.Schedule NameEval.Schedule.Clips
open NameCode OldDef HullTriangle EarlyTable
namespace Model
noncomputable def base (_M : Model H b S P) (x : O H) : Slot H k b :=
  ⟨baseDigit H k x,.inl rfl⟩
theorem base_next (M : Model H b S P) (x : O H) :
    (M.base x).next = M.base (next H x) := Subtype.ext (advance_base H k x)

variable {S : Names.System (Index H k) (Symbol H k)}
    {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
    (T : EarlyTable H k S) (vl : Constructible Truth.checks (part V))
    (M : Model H b S P) (F : Copy C M.head)
    (e : ∀ x, (F.e x).val = view vl S x)
include T e

theorem level_eq (i : O H) :
    M.level (M.base i) = (F.e (Early H vl i)).val := by
  apply Canonical.ext M.head
  intro z
  rw [M.level_show,e,show (M.base i).val = baseDigit H k i from rfl,
    T.level vl,M.rows.member,T.members vl]

theorem successor (i : O H) (d t : S.Obj)
    (r : Truth.RowTest P (M.level (M.base i)) d t) :
    Levels.Def P (Truth.tests P) (M.level (M.base i).next)
      (M.level (M.base i)) d t := by
  obtain ⟨v,s,q,h⟩ := early_defines H vl i
  rw [level_eq T vl M F e] at r
  rw [base_next,level_eq T vl M F e,level_eq T vl M F e]
  obtain ⟨rfl,rfl⟩ := Truth.row_unique M.head r (F.row q)
  exact F.defines h
end Model

namespace Assembly
variable {B : OldDef.Base} {n : Limit B.H}
    {S : Names.System (Index B.H 0) (Symbol B.H 0)}
    {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding B.H P}
    (vl : Constructible Truth.checks (part B.V)) (T : EarlyTable B.H 0 S)
    (M : Model B.H (n) S P) (F : Copy C M.head)
    (e : ∀ x, (F.e x).val = view vl S x)
include T e
theorem next_rows (h : NameRead S C) (r : Rows S n) : M.NextRows := by
  intro i d t w
  rcases covered (B:=B) (n:=n) (i:=i.val) i.property with ⟨v,l⟩|p
  · have l' : i = M.base v := Subtype.ext l
    subst i
    exact M.successor T vl F e v d t w
  obtain ⟨R,c,u,l⟩ := r i.val p
  obtain ⟨Z,g,a⟩ := Words.certificate F (i:=i) T.stage h u c l
  exact g.defn (fun _ _ _ _ _ => M.differences h T.stage a _ _) w

theorem histories (h : NameRead S C) (r : Rows S n)
    (i : Slot B.H 0 (n)) : M.Has i :=
  M.available (h.query T.stage) (next_rows vl T M F e h r) i

#print axioms histories
end Assembly

end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

