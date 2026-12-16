import ZThree.SparseTest

/-! Bounded tests for all-slot vertical extension and for each
single image equation. -/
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

variable {ψ : Query} {a' b' c' : X → Obj D}

theorem cert_ExtendsAt [Reports H ψ] (p : Datum H τ x) (q : Datum H τ y)
    (n : Datum H τ z) (u : Datum H τ a') :
    Statement H τ (fun v θ _ w => ExtendsAt v G θ ψ (x w) (y w) (z w) (a' w)) := by
  unfold ExtendsAt Here
  lab_form

theorem cert_BranchReach [Reports H ψ] (p : Datum H τ x) (q : Datum H τ y)
    (n : Datum H τ z) (u : Datum H τ a') (g : Datum H τ b') :
    Statement H τ (fun v θ _ w => Branch.Reach v G θ ψ (x w) (y w) (z w) (a' w) (b' w)) := by
  have m : Statement H τ (fun v θ _ w => ExtendsAt v G θ ψ (x w) (z w) (a' w) (b' w) ∧
      EveryEntry (b' w) (fun i j => (y w=i ∨ before (y w) i) → v.position i →
        ExtendsAt v G θ ψ (x w) i j (Branch.trim i (b' w)))) := by
    unfold EveryEntry
    lab_form
  exact m.congr fun _ _ _ _ _ _ => ⟨fun h => ⟨h.1,entry_iff.mp h.2⟩,
    fun d => ⟨d.root,entry_iff.mpr d.steps⟩⟩

theorem cert_MapsTo (p : Datum H τ x) (q : Datum H τ y)
    (n : Datum H τ z) (u : Datum H τ a') (g : Datum H τ b') :
    Ground H τ (fun w => MapsTo (x w) (y w) (z w) (a' w) (b' w)) := by
  unfold MapsTo
  lab_form

theorem cert_exitSlot [_root_.Countable M.R] [_root_.Countable M.F]
    (p : Datum H τ x) (q : Numeric H τ a) :
    Datum H τ (fun w => exitSlot t (x w) (a w)) := by
  unfold exitSlot
  lab_form

theorem cert_Duet {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Ground H τ (fun u => Arith.Moves.Duet (digits D t) (a0 u) (a1 u)) :=
  test2 (t:=t) Arith.Moves.Duet
    (Arith.Moves.Duet_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1


variable [_root_.Countable M.R] [_root_.Countable M.F]
theorem cert_mate {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Numeric H τ (fun u => Arith.Moves.mate (digits D t) (a0 u) (a1 u) (a2 u)) :=
  op3 (t:=t) Arith.Moves.mate
    (Arith.Moves.mate_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2



macro "row_form" : tactic => `(tactic| repeat' first | lab_step | apply cert_BranchReach)

#print axioms cert_BranchReach
end GapStudy.ThreeSort.Local.Obj.Lab
