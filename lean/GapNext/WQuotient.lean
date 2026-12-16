/-
Adapted from OneYTruth/BareGap/Quotient.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.WCompare

/-! Bounded readability and the late computation on the total comparison table. -/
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

include h
theorem no_child {X : Type} {Γ : Set (X → B.U)} {s : X → Sym 0 B}
    (x : Seen B.H Γ s) :
    BoundedDef.Def B.V Γ (fun y => ¬∃ u, child R u (s y)) := by
  refine BoundedDef.Def.neg (seenEx ?_)
  intro Y Δ π m u a
  exact a.test (x.comp m) (child_read h.read)

theorem eq_read : SymbolRead B.H (equivalent n R) := by
  intro X Γ s t l a u b
  have p := Windowed.readable B.H n 0 (fun x => (s x).1) l.first l.rest
  have q := Windowed.readable B.H n 0 (fun x => (t x).1) u.first u.rest
  have w : BoundedDef.Def B.V Γ (fun x => Live B.H n (max (s x).1 (t x).1)) := by
    refine (p.and q).congr fun x => ?_
    exact ⟨fun ⟨p,q⟩ => (max_choice _ _).elim (fun e => e.symm ▸ p) (fun e => e.symm ▸ q),
      fun c => ⟨downward (le_max_left _ _) c,downward (le_max_right _ _) c⟩⟩
  exact (same_read h.read s t l a u b).or (w.neg.and ((h.no_child (s:=s) ⟨l,a⟩).and
    (h.no_child (s:=t) ⟨u,b⟩)))

include vl
theorem actual (i : Ix 0 B) (w : valid n i) :
    Computes B.H i (h.table vl).same (h.table vl).member (value R i) := by
  have l := valid_inside w
  intro m d f g
  refine (h.computes i w m d f g).trans ?_
  unfold EvalBody
  apply and_congr Iff.rfl
  apply and_congr_right
  intro u
  apply exists_congr
  intro p
  refine or_congr (and_congr Iff.rfl ?_) (or_congr (and_congr Iff.rfl ?_) Iff.rfl)
  · exact atoms u (fun _ _ a b => (on_pair (R:=R) (downward a.le l) (downward b.le l)).symm)
  refine atoms u fun s t a b => exists_congr fun y => and_congr_right fun z => ?_
  exact (on_pair (R:=R) (downward a.le l) (downward (h.prior z).le (h.beforeEnd z))).symm

theorem names :
    ∃ (S : Names.System (Index B.H 0) (Symbol B.H 0)) (P : ℕ → S.Obj → S.Obj → Prop)
      (C : Coding B.H P), Mem P = S.mem ∧ NameRead S C ∧ EarlyTable B.H 0 S ∧
      (∀ i, valid n i → ∃ T, Realizes S i T ∧ SatRead B.H i T ∧
        ∀ z s, S.child s (i,z) ↔ LateChild B.H i T z s) ∧
      (∀ s t, S.child s t → Live B.H n t.1) ∧ S.toTable = h.table vl := by
  obtain ⟨S,P,C,e,m,d⟩ := fromTable (h.table vl) rfl h.eq_read (child_read h.read)
  have st : S.stage = Prod.fst := congrArg Names.Table.stage e
  have c : S.child = child R := congrArg Names.Table.child e
  have eq : (fun x y => S.name x = S.name y) = (h.table vl).same :=
    (funext fun x => funext fun y => propext (S.eq_name x y)).trans
      (congrArg Names.Table.same e)
  have mem : (fun x y => S.mem (S.name x) (S.name y)) = (h.table vl).member :=
    congrArg Names.Table.member e
  refine ⟨S,P,C,m,d,⟨st,?_,fun _ _ _ _ => EarlyRead.eq d.early _ _ _ _⟩,?_,?_,e⟩
  · rw [c]
    exact h.initial_row
  · intro i l
    refine ⟨value R i,?_,sat_read h.read i,?_⟩
    · unfold Realizes
      rw [eq,mem]
      exact h.actual vl i l
    rw [c]
    exact h.late l
  rw [c]
  exact fun _ _ => h.beforeEnd
end Solution

#print axioms Solution.names
end
end Clips
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule

