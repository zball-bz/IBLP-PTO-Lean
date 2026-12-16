/-
Adapted from OneYTruth/BareGap/Span.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.Windowed

/-! Finite initial segments of the schedule. Outside the chosen blocks no row contributes any entries. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
open Reduct Function OldDef NameCode Uniform OldSyntax
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
attribute [local instance] indexOrder
namespace Clips
open Windowed
open Schedule.Blocks (lead early oldChild oldSame matchOld first_iff)
variable {B : Base} {n : Limit B.H} {s t u v : Sym 0 B} {i j : Ix 0 B} {R : History 0 B}
noncomputable section

def valid (n : Limit B.H) (i : Ix 0 B) :=
  (ofLex i).1 = bump B.H (zNum B.H) ∧ last B.H i < n.val

theorem downward (l : i ≤ j) (a : Live B.H n j) : Live B.H n i := a.down l

theorem covered (v : Live B.H n i) : (∃ x, i = baseDigit B.H 0 x) ∨ valid n i := by
  rcases v with h | h
  · exact .inl ((first_iff i).mp h)
  exact .inr h

theorem later (a : valid n i) : Late B.H i :=
  Blocks.later (n:=0) ⟨⟨0,by decide⟩,a.1⟩

theorem valid_inside (a : valid n i) : Live B.H n i := .inr a

structure Solution (n : Limit B.H) (R : History 0 B) : Prop where
  read : ReadsPhase B.H (X:=Unit) ∅ (fun _ => R)
  old : ∀ p z, lead p = zNum B.H → (R p z ↔ early B p z (fun _ _ => False))
  rows : letI := numOrder B.H
         ∀ p z, valid n (ofLex p).1 → (R p z ↔ process 0 B p z (prev R p))
  off : ∀ p z, R p z → Live B.H n (ofLex p).1

namespace Solution
variable (h : Solution n R)
include h

theorem initial_row (i : O B.H) (x : Obj B) (s : Sym 0 B) :
    child R s (baseDigit B.H 0 i,x) ↔ ∃ j, j < i ∧ s.1 = baseDigit B.H 0 j ∧
      Mem (part B.V) (EarlyOut B.H j s.2) (EarlyOut B.H i x) := by
  unfold child
  rw [h.old _ _ rfl]
  change (zNum B.H = zNum B.H ∧ (one B = one B ∧ oldChild _ _ ∨ one B = two B ∧ _)) ↔ _
  simp only [one_ne_two,true_and,false_and,or_false,oldChild,childKey_eq,and_assoc]
  constructor
  · rintro ⟨_,_,rfl,rfl,j,e,r⟩
    obtain rfl := (base_lt B.H 0).injective e
    exact r
  exact fun a => ⟨_,_,rfl,rfl,i,rfl,a⟩

theorem old_same (i j : O B.H) (x y : Obj B) :
    same R (baseDigit B.H 0 i,x) (baseDigit B.H 0 j,y) ↔
      EarlyOut B.H i x = EarlyOut B.H j y := by
  have v := max_choice (baseDigit B.H 0 i) (baseDigit B.H 0 j)
  have l : (ofLex (max (baseDigit B.H 0 i) (baseDigit B.H 0 j))).1 = zNum B.H :=
    v.elim (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl)
  unfold same
  rw [h.old (time (max (baseDigit B.H 0 i) (baseDigit B.H 0 j)) (two B) (zNum B.H)) _ l]
  unfold early
  simp only [l,lead,time,ofLex_toLex,(one_ne_two B).symm,true_and,false_and,false_or,
    oldSame,eqKey_eq,and_assoc]
  constructor
  · rintro ⟨_,_,rfl,rfl,k,e,m,f,t⟩
    obtain rfl := (base_lt B.H 0).injective e
    obtain rfl := (base_lt B.H 0).injective f
    exact t
  exact fun a => ⟨_,_,rfl,rfl,i,rfl,j,rfl,a⟩

end Solution

#print axioms Solution.old_same
end
end Clips
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule

