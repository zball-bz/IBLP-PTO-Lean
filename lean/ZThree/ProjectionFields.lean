import ZThree.CarryGraphs

/-! A projection may shorten a marked path, raise its final
exit, or restrict a pending graph while keeping the entire
composite at the new destination. The physical diagram is fixed.
-/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    (t : History.TrueArithmetic M)
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

def CanChange (d : Obj D) (s : M.N) (x : Obj D) :=
  let i := tip A s
  (Arith.Moves.slot A s i=Arith.Moves.slot A (sheet d) i ∧
    (start A s i ↔ start A (sheet d) i) ∧ x=pos d i) ∨
  (Arith.Moves.slot A (sheet d) i≠0 ∧ Arith.Moves.slot A s i=0 ∧ ¬hot A s i ∧
    before (pos d i) x) ∨
  (Arith.Moves.slot A (sheet d) i=0 ∧ Arith.Moves.slot A s i=0 ∧ start A s i ∧
    ¬hot A s i ∧ (pos d i=x ∨ before (pos d i) x))

structure Fold (d s : Obj D) : Prop where
  numeric : Prune A (sheet d) (sheet s)
  positions : ∀ i, Arith.Moves.on A (sheet s) i → i < tip A (sheet s) → pos s i=pos d i
  relays : ∀ i, Arith.Moves.on A (sheet s) i → i < tip A (sheet s) →
    hot A (sheet s) i → J s i=J d i
  last : CanChange t d (sheet s) (pos s (tip A (sheet s)))
  pending : hot A (sheet s) (tip A (sheet s)) →
    Sub (J s (tip A (sheet s))) (J d (tip A (sheet s))) ∧
    rayAt s (rho A (sheet s) (tip A (sheet s))) (tip A (sheet s))=
      rayAt d (rho A (sheet s) (tip A (sheet s))) (tip A (sheet s))

theorem cert_Prune (d : Numeric H τ a) (s : Numeric H τ b) :
    Ground H τ (fun z => Prune A (a z) (b z)) :=
  test2 (t:=t) Arith.Moves.Prune
    (Prune_def (coord (n:=2) 0) (coord (n:=2) 1)) d s

theorem fold_iff : Fold t d s ↔ Prune A (sheet d) (sheet s) ∧
    (∀ i, Arith.Moves.on A (sheet s) i → i < tip A (sheet s) → pos s i=pos d i) ∧
    (∀ i, Arith.Moves.on A (sheet s) i → i < tip A (sheet s) →
      hot A (sheet s) i → J s i=J d i) ∧
    CanChange t d (sheet s) (pos s (tip A (sheet s))) ∧
    (hot A (sheet s) (tip A (sheet s)) →
      Sub (J s (tip A (sheet s))) (J d (tip A (sheet s))) ∧
      rayAt s (rho A (sheet s) (tip A (sheet s))) (tip A (sheet s))=
        rayAt d (rho A (sheet s) (tip A (sheet s))) (tip A (sheet s))) :=
  ⟨fun p => ⟨p.numeric,p.positions,p.relays,p.last,p.pending⟩,
    fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

variable [_root_.Countable M.R] [_root_.Countable M.F]
theorem cert_CanChange (d : Datum H τ x) (s : Numeric H τ a) (u : Datum H τ y) :
    Ground H τ (fun z => CanChange t (x z) (a z) (y z)) := by
  unfold CanChange
  dsimp only
  lab_form

theorem cert_Fold (d : Datum H τ x) (s : Datum H τ y) :
    Ground H τ (fun z => Fold t (x z) (y z)) := by
  simp only [fold_iff]
  lab_form

theorem fold_support (H : Gauge W K P G) (v : Generic W K P) :
    v.Supported (extra (OneArg D)) (fun z => Fold t z.1 z.2) :=
  (cert_Fold t (H:=H) (Datum.var (x:=id) (τ:=OneArg D) rfl).fst
    (Datum.snd _ _)).supported v (.eq 0 0) (Mark.const H.numbers.zero)

#print axioms fold_support
end GapStudy.ThreeSort.Local.Obj.Lab
