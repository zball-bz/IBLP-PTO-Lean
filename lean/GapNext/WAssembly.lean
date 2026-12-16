/-
Adapted from OneYTruth/BareGap/Assembly.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.WQuotient
import GapNext.WMinimal
import GapNext.WSlotRead

/-! Coverage and local comprehension from the finite sequence of block recursions. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Limit H} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

open NameEval NameEval.Schedule NameEval.Schedule.Clips
open NameCode OldDef HullTriangle
namespace Assembly
variable {B : OldDef.Base} {n : Limit B.H}
    {S : Names.System (Index B.H 0) (Symbol B.H 0)}
    {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding B.H P}

theorem interior (B : OldDef.Base) (n : Limit B.H) : Live B.H n (blockEnd B.H 0) := by
  let i := gate B.H 0 (bump B.H (zNum B.H))
  have e : valid n i := ⟨rfl,n.property.1⟩
  exact (valid_inside e).down (le_of_not_gt (fun l => later e ((before_end B.H i).mp l)))

def Rows (S : Names.System (Index B.H 0) (Symbol B.H 0)) (n : Limit B.H) :=
  ∀ i, valid n i → ∃ T, Realizes S i T ∧ SatRead B.H i T ∧
    ∀ z s, S.child s (i,z) ↔ LateChild B.H i T z s

theorem local_rows (vl : Constructible Truth.checks (part B.V)) (m : Mem P = S.mem)
    (d : NameRead S C) (T : EarlyTable B.H 0 S) (r : Rows S n)
    (u : ∀ s t, S.child s t → Live B.H n t.1) :
    Local B.H (n) S P := by
  have z := (interior B n).down (begin_le B.H _)
  refine ⟨m,z,?_,?_,d.minima T.stage m⟩
  · intro y
    obtain ⟨x,rfl⟩ := S.onto y
    by_cases h : ∃ v, S.child v x
    · obtain ⟨v,t⟩ := h
      exact ⟨advance B.H x.1,(show Live B.H (n) x.1 from u _ _ t).succ,
        x,by rw [T.stage]; exact advance_gt _ _,rfl⟩
    let a : Symbol B.H 0 := (beginIndex B.H 0,x.2)
    refine ⟨advance B.H (beginIndex B.H 0),z.succ,a,by rw [T.stage]; exact advance_gt _ _,?_⟩
    apply S.extensional
    intro w
    rw [S.mem_iff,S.mem_iff]
    apply iff_of_false _ (fun ⟨v,t,_⟩ => h ⟨v,t⟩)
    rintro ⟨v,t,_⟩
    have l := S.old t
    rw [T.stage] at l
    exact (begin_le B.H v.1).not_gt l
  intro i j w l φ f σ
  rcases covered (B:=B) (n:=n) w with ⟨v,rfl⟩|p
  · exact T.define vl l f σ
  obtain ⟨R,c,_,e⟩ := r i p
  obtain ⟨a,t⟩ := late_formula c T.stage f σ
  refine ⟨S.name (i,a),⟨_,by rw [T.stage]; exact l,rfl⟩,fun y => ?_⟩
  rw [S.mem_iff]
  constructor
  · rintro ⟨s,b,rfl⟩
    exact ((t _).mp ((e _ _).mp b)).2
  rintro ⟨z,rfl,p⟩
  obtain ⟨s,l,f⟩ := z.property
  rw [T.stage] at l
  exact ⟨s,(e _ _).mpr ((t _).mpr ⟨l,z,f.symm,p⟩),f⟩

#print axioms local_rows
end Assembly

end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

