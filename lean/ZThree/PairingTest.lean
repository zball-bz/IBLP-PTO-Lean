import ZThree.ReachTest

/-! A usable paired row can be quantified in the generic
induction language, including its checks on whole graphs. -/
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

variable {ψ : Query} {R : (digits D t).N}
local notation "PI" => pivot A R
local notation "MN" => minPt A R

theorem paired_iff : PairedRow t v G θ ψ d R c g ↔
    Duet A (sheet d) R ∧ Guide v G θ ψ (pos d MN) (pos d PI) c g (exitSlot t d R) ∧
      (∀ i, Arith.Moves.on A (sheet d) i → MN ≤ i → i < PI →
        MapsTo g (pos d PI) c (pos d i) (pos d (mate A (sheet d) R i))) ∧
      ∀ i j, edge A (sheet d) i j → MN ≤ i → j ≤ PI →
        Arith.Moves.slot A (sheet d) j=0 →
        rayAt d j (mate A (sheet d) R i)=Branch.trim (pos d j) g :=
  ⟨fun p => ⟨p.numeric,p.guide,p.points,p.relays⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

variable [_root_.Countable M.R] [_root_.Countable M.F] [Reports H ψ]

theorem cert_PairedRow (p : Datum H τ x) (q : Numeric H τ a)
    (m : Datum H τ y) (k : Datum H τ z) :
    Statement H τ (fun v θ _ w => PairedRow t v G θ ψ (x w) (a w) (y w) (z w)) := by
  have h : Statement H τ (fun v θ _ w =>
      Duet A (sheet (x w)) (a w) ∧
      Guide v G θ ψ (pos (x w) (minPt A (a w))) (pos (x w) (pivot A (a w)))
        (y w) (z w) (exitSlot t (x w) (a w)) ∧
      (∀ i, Arith.Moves.on A (sheet (x w)) i → minPt A (a w) ≤ i → i < pivot A (a w) →
        MapsTo (z w) (pos (x w) (pivot A (a w))) (y w) (pos (x w) i)
          (pos (x w) (mate A (sheet (x w)) (a w) i))) ∧
      ∀ i j, edge A (sheet (x w)) i j → minPt A (a w) ≤ i → j ≤ pivot A (a w) →
        Arith.Moves.slot A (sheet (x w)) j=0 →
        rayAt (x w) j (mate A (sheet (x w)) (a w) i)=Branch.trim (pos (x w) j) (z w)) := by
    row_form
  exact h.congr fun _ _ _ _ _ _ => paired_iff.symm

#print axioms cert_PairedRow
end GapStudy.ThreeSort.Local.Obj.Lab
