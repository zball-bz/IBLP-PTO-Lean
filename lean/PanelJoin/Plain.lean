import PanelJoin.Defense
import ZThree.UsableSingle

namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}


/-! The two cold rows. -/
open Terms
theorem cert_PairRow {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Ground H τ (fun u => Arith.Moves.PairRow (digits D t) (a0 u)) :=
  test1 (t:=t) Arith.Moves.PairRow
    (Arith.Moves.PairRow_def (coord (n:=1) 0)) h0

theorem cert_Triple {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Ground H τ (fun u => Arith.Moves.Triple (digits D t) (a0 u) (a1 u)) :=
  test2 (t:=t) Arith.Moves.Triple
    (Arith.Moves.Triple_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1


variable [_root_.Countable M.R] [_root_.Countable M.F]
theorem cert_paired {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.paired (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.paired
    (Arith.Moves.paired_def (coord (n:=1) 0)) h0

theorem cert_tripled {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.tripled (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.tripled
    (Arith.Moves.tripled_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1


def PairAdded (t : History.TrueArithmetic M) (c r d s : Obj D) :=
  Quiet t c r d s ∧ PairRow (digits D t) (sheet d) ∧
    pos d (tip (digits D t) (sheet d))=c ∧ sheet s=paired (digits D t) (sheet d)

def ThreeAdded (t : History.TrueArithmetic M) (c r d s : Obj D) :=
  Quiet t c r d s ∧ pos d (tip (digits D t) (sheet d))=c ∧
    ∃ a, Arith.Moves.Triple (digits D t) (sheet d) a ∧ sheet s=tripled (digits D t) (sheet d) a

theorem support_pairAdded (H : Gauge W K P G) (v : Generic W K P) (x : W.has c) (y : W.has r) :
    v.Supported (TwoArg D) (fun z => PairAdded t c r z.1 z.2) := by
  refine support_pair_two H v (B:=PairAdded t) x y ?_
  unfold PairAdded
  lab_form

theorem support_threeAdded (H : Gauge W K P G) (v : Generic W K P) (x : W.has c) (y : W.has r) :
    v.Supported (TwoArg D) (fun z => ThreeAdded t c r z.1 z.2) := by
  refine support_pair_two H v (B:=ThreeAdded t) x y ?_
  unfold ThreeAdded
  lab_form

theorem attach_two (p : Plays t H v θ) (wc : W.has c) (x0 : Cert v G θ c (tag D 1) d)
    (a : PairRow A (sheet d)) (b : pos d (tip A (sheet d))=c) :
    ∃ s, W.has s ∧ Paint t v s ∧ PairAdded t c (tag D 1) d s := by
  have y := (added a.live (twoRow A (sheet d)) 1 0 0 0).slot
  obtain ⟨s,l,h,r,g⟩ := attach_cold p wc x0 a.silent
    ⟨fun f => ((pos_one A).ne (f.symm.trans y)).elim, fun _ => b⟩
    (by erw [y];rfl)
  exact ⟨s,l,h,r,a,b,g⟩

theorem attach_three (p : Plays t H v θ) (wc : W.has c) (x0 : Cert v G θ c (tag D 2) d)
    (a : Arith.Moves.Triple A (sheet d) n) (b : pos d (tip A (sheet d))=c) :
    ∃ s, W.has s ∧ Paint t v s ∧ ThreeAdded t c (tag D 2) d s ∧ sheet s=tripled A (sheet d) n := by
  have y := (added a.live (threeRow A (sheet d) n) (1+1) 0 0 0).slot
  obtain ⟨s,l,h,r,g⟩ := attach_cold p wc x0 a.silent
    ⟨fun f => (((pos_one A).trans_le le_self_add).ne (f.symm.trans y)).elim, fun _ => b⟩
    (by erw [y,Arith.Moves.add_one];rfl)
  exact ⟨s,l,h,⟨r,b,n,a,g⟩,g⟩

end GapStudy.ThreeSort.Local.Obj.Lab
