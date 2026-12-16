/-
Adapted from OneYTruth/BareGap/Compare.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.WActive

/-! Extend the comparison table to the total address type by giving every out-of-range symbol the empty extension. This adds no elements to the quotient. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
open Reduct Function OldDef NameCode Uniform OldSyntax
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
attribute [local instance] indexOrder
namespace Clips
open Windowed
open Schedule.Blocks (lead early oldChild oldSame matchOld first_iff)
variable {B : Base} {n : Limit B.H} {s t u v : Sym 0 B} {i j : Ix 0 B} {R : History 0 B}
noncomputable section

namespace Solution
variable (h : Solution n R) (vl : Constructible Truth.checks (part B.V))
include h vl

theorem child_at (i : O B.H) (x y : Obj B) (m : Mem (part B.V) y (EarlyOut B.H i x)) :
    child R (baseDigit B.H 0 (earlyBirth B.H vl y),y) (baseDigit B.H 0 i,x) := by
  refine (h.initial_row _ _ _).mpr ⟨_,earlyOut_child B.H vl m,rfl,?_⟩
  change Mem (part B.V) (EarlyOut B.H (earlyBirth B.H vl y) y) _
  rwa [earlyOut_at]

theorem old_compare (i j : O B.H) (x y : Obj B) :
    same R (baseDigit B.H 0 i,x) (baseDigit B.H 0 j,y) ↔
      compare R (baseDigit B.H 0 i,x) (baseDigit B.H 0 j,y) := by
  rw [h.old_same]
  constructor
  · intro e
    constructor
    · rintro ⟨v,z⟩ c
      obtain ⟨b,_,rfl,l⟩ := (h.initial_row _ _ _).mp c
      have m : Mem (part B.V) (EarlyOut B.H b z) (EarlyOut B.H j y) := e ▸ l
      exact ⟨_,h.child_at vl _ _ _ m,(h.old_same _ _ _ _).mpr (earlyOut_at _ _ _).symm⟩
    rintro ⟨v,z⟩ c
    obtain ⟨b,_,rfl,l⟩ := (h.initial_row _ _ _).mp c
    have m : Mem (part B.V) (EarlyOut B.H b z) (EarlyOut B.H i x) := e.symm ▸ l
    exact ⟨_,h.child_at vl _ _ _ m,(h.old_same _ _ _ _).mpr (earlyOut_at _ _ _)⟩
  rintro ⟨p,q⟩
  apply Image.ext B.H.model
  intro u
  constructor
  · intro m
    obtain ⟨⟨v,z⟩,c,h'⟩ := p _ (h.child_at vl _ _ _ m)
    obtain ⟨b,_,rfl,l⟩ := (h.initial_row _ _ _).mp c
    have g := (h.old_same _ _ _ _).mp h'
    rw [earlyOut_at] at g
    exact g.symm ▸ l
  intro m
  obtain ⟨⟨v,z⟩,c,h'⟩ := q _ (h.child_at vl _ _ _ m)
  obtain ⟨b,_,rfl,l⟩ := (h.initial_row _ _ _).mp c
  have g := (h.old_same _ _ _ _).mp h'
  rw [earlyOut_at] at g
  exact g ▸ l

theorem compare_in (s t : Sym 0 B) (a : Live B.H n (max s.1 t.1)) :
    same R s t ↔ compare R s t := by
  rcases covered a with ⟨i,e⟩|v
  · have cut {j : Ix 0 B} (l : j ≤ baseDigit B.H 0 i) : ∃ k, j = baseDigit B.H 0 k := by
      rcases l.lt_or_eq with t|t
      · obtain ⟨k,_,w⟩ := base_below B.H t
        exact ⟨_,w⟩
      exact ⟨_,t⟩
    rcases s with ⟨p,x⟩
    rcases t with ⟨q,y⟩
    change max p q = _ at e
    obtain ⟨b,rfl⟩ := cut ((le_max_left _ _).trans e.le)
    obtain ⟨j,rfl⟩ := cut ((le_max_right _ _).trans e.le)
    exact h.old_compare vl _ _ _ _
  exact h.compares _ _ v

def emptyMatch (R : History 0 B) (s t : Sym 0 B) :=
  (¬∃ u, child R u s) ∧ (¬∃ u, child R u t)

def equivalent (n : Limit B.H) (R : History 0 B) (s t : Sym 0 B) :=
  same R s t ∨ (¬Live B.H n (max s.1 t.1) ∧ emptyMatch R s t)

omit vl in
theorem beforeEnd {s t : Sym 0 B} (a : child R s t) : Live B.H n t.1 := h.off _ _ a

omit h vl in
theorem on_pair {s t : Sym 0 B} (l : Live B.H n s.1) (m : Live B.H n t.1) :
    equivalent n R s t ↔ same R s t :=
  or_iff_left fun ⟨b,_⟩ => b ((max_choice s.1 t.1).elim (fun e => e.symm ▸ l) (fun e => e.symm ▸ m))

theorem compare_all (s t : Sym 0 B) : equivalent n R s t ↔ compare R s t := by
  by_cases a : Live B.H n (max s.1 t.1)
  · exact (on_pair (downward (le_max_left _ _) a) (downward (le_max_right _ _) a)).trans
      (h.compare_in vl s t a)
  have z : ¬same R s t := fun l => a (h.off _ _ l)
  rw [equivalent,or_iff_right z,and_iff_right a]
  constructor
  · exact fun ⟨l,m⟩ => ⟨fun u t => (l ⟨u,t⟩).elim,fun u t => (m ⟨u,t⟩).elim⟩
  rintro ⟨p,q⟩
  constructor
  · rintro ⟨u,c⟩
    obtain ⟨v,d,_⟩ := p u c
    exact a ((max_choice s.1 t.1).elim (fun e => e.symm ▸ h.beforeEnd c) (fun e => e.symm ▸ h.beforeEnd d))
  rintro ⟨v,d⟩
  obtain ⟨u,c,_⟩ := q v d
  exact a ((max_choice s.1 t.1).elim (fun e => e.symm ▸ h.beforeEnd c) (fun e => e.symm ▸ h.beforeEnd d))

def table (h : Solution n R) (vl : Constructible Truth.checks (part B.V)) :
    Names.Table (Index B.H 0) (Sym 0 B) where
  stage := Prod.fst
  child := child R
  old := h.prior
  same := equivalent n R
  compare s t := by
    refine (h.compare_all vl s t).trans (and_congr ?_ ?_)
    · exact forall_congr' fun x => imp_congr_right fun l => exists_congr fun y =>
        and_congr_right fun m => (on_pair (downward (h.prior l).le (h.beforeEnd l))
          (downward (h.prior m).le (h.beforeEnd m))).symm
    exact forall_congr' fun y => imp_congr_right fun m => exists_congr fun x =>
      and_congr_right fun l => (on_pair (downward (h.prior l).le (h.beforeEnd l))
        (downward (h.prior m).le (h.beforeEnd m))).symm
end Solution
#print axioms Solution.table
end
end Clips
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule

