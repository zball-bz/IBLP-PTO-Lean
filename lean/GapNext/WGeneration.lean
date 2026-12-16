/-
Adapted from OneYTruth/BareGap/Generation.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.WRoom

/-! Generation at an active address, including raw internal codes and the converse decoding condition. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Limit H} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

open Truth Parse
namespace Model
variable (M : Model H b S P) {i : Slot H k b}

structure Generation (i : Slot H k b) (R : S.Obj → S.Obj → Prop) : Prop where
  correct : Correct P (M.level i) R
  decode : ∀ x, S.stage x = i.val → ∃ f v, Legal P (M.level i) f v ∧ HeadClock.Model.Describes S P i.val R f v x
  build : ∀ f v, Legal P (M.level i) f v → ∃ x, S.stage x = i.val ∧ HeadClock.Model.Describes S P i.val R f v x

def Tests (i : Slot H k b) (R : S.Obj → S.Obj → Prop) :=
  ∀ d t, Mem P d (M.level i.middle) → Mem P t (M.level i.high) →
    RowTest P (M.level i) d t → Differences P (M.level i) R (Graph.Entry P t)

variable {M} {R : S.Obj → S.Obj → Prop} {d t f v : S.Obj} {y : X}

theorem Generation.read (g : M.Generation i R) (r : RowTest P (M.level i) d t)
    (bad : Differences P (M.level i) R (Graph.Entry P t)) (l : Legal P (M.level i) f v)
    (e : HeadClock.Model.Describes S P i.val R f v y) :
    Levels.Defines P (tests P) (M.level i) d t f v (S.name y) := by
  intro z
  rw [show Mem P z (S.name y) = S.mem z (S.name y) from
    congrFun (congrFun M.rows.member z) _, S.mem_iff]
  constructor
  · rintro ⟨x,m,rfl⟩
    obtain ⟨k,q⟩ := (e x).mp m
    have h := (M.level_show i _).mpr ⟨x,k,rfl⟩
    exact ⟨h,(select_iff M.head g.correct r bad l h).mp q⟩
  rintro ⟨m,q⟩
  obtain ⟨x,k,rfl⟩ := (M.level_show _ _).mp m
  exact ⟨x,(e x).mpr ⟨k,(select_iff M.head g.correct r bad l m).mpr q⟩,rfl⟩

theorem Generation.defn (g : M.Generation i R) (test : M.Tests i R)
    (r : RowTest P (M.level i) d t) :
    Levels.Def P (tests P) (M.level i.next) (M.level i) d t := by
  obtain ⟨a,b,u,w,s⟩ := M.cover_row i
  obtain ⟨rfl,rfl⟩ := row_unique M.head s r
  have bad := test _ _ u w s
  constructor
  · intro x m
    obtain ⟨x,l,rfl⟩ := (M.level_show _ _).mp m
    rcases ((index_trichotomy H _ _).mp l).lt_or_eq with h|h
    · exact old_definition M.head (M.tower.step i).tr s ((M.level_show _ _).mpr ⟨x,h,rfl⟩)
    obtain ⟨f,v,q,e⟩ := g.decode x h
    exact ⟨_,_,(legal_iff s.1).mp q,g.read s bad q e⟩
  intro f v p
  have q := (legal_iff s.1).mpr p
  obtain ⟨x,l,e⟩ := g.build f v q
  exact ⟨S.name x,(M.level_show _ _).mpr ⟨x,l.trans_lt (advance_gt H i.val),rfl⟩,g.read s bad q e⟩


end Model
#print axioms Model.Generation.defn

end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

