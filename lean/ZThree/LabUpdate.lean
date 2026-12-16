import ZThree.LabChallenge

/-! Every arithmetic reply has to extend the literal supplier.
Only labels at its private top are evaluated again. -/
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

def LowerCopy (d : Obj D) (k : (A).N) (u w : Obj D) :=
  ∀ i, i < Arith.Moves.φ A k (Arith.Moves.P A k) → Arith.Moves.on A (sheet w) i →
    pos w i=replaceAt (top D) (cutAt t d k) (pos u i) ∧
    (hot A (sheet w) i → J w i=J u i)

def OldPoints (d : Obj D) (k : (A).N) (w : Obj D) :=
  ∀ i, Arith.Moves.on A (sheet d) i → Arith.Moves.P A k ≤ i →
    pos w (Arith.Moves.φ A k i)=pos d i

def NewPoints (d : Obj D) (k : (A).N) (w : Obj D) :=
  ∀ i, Arith.Moves.on A (sheet d) i → Arith.Moves.P A k ≤ i → hot A (sheet d) i →
    ∀ j, j ≤ width A k (sheet d) (sheet w) i →
      (0 < j → pos w (side A k i j)≠top D ∧ pos w (Arith.Moves.φ A k i+j)≠top D ∧
        At (J d i) (pos w (side A k i j)) (pos w (Arith.Moves.φ A k i+j))) ∧
      (hot A (sheet w) (Arith.Moves.φ A k i+j) →
        pos w (side A k i (j+1))≠top D ∧
        J w (Arith.Moves.φ A k i+j)=trim (pos w (side A k i (j+1))) (J d i))

structure Update (v : Generic W K P) (b r d : Obj D) (k : (A).N) (u w : Obj D) : Prop where
  step : Step A (sheet d) k (sheet u) (sheet w)
  result : Visible t v b r w
  copy : LowerCopy t d k u w
  bases : OldPoints t d k w
  new : NewPoints t d k w

theorem update_iff {v : Generic W K P} {r : Obj D} {k : (A).N} :
    Update t v i r d k u w ↔ Step A (sheet d) k (sheet u) (sheet w) ∧
      Visible t v i r w ∧ LowerCopy t d k u w ∧ OldPoints t d k w ∧ NewPoints t d k w :=
  ⟨fun h => ⟨h.step,h.result,h.copy,h.bases,h.new⟩,fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩


variable [_root_.Countable M.R] [_root_.Countable M.F]
theorem cert_LowerCopy (d : Datum H τ x) (k : Numeric H τ a)
    (u : Datum H τ y) (w : Datum H τ z) :
    Ground H τ (fun s => LowerCopy t (x s) (a s) (y s) (z s)) := by
  unfold LowerCopy
  lab_form

theorem cert_OldPoints (d : Datum H τ x) (k : Numeric H τ a) (w : Datum H τ z) :
    Ground H τ (fun s => OldPoints t (x s) (a s) (z s)) := by
  unfold OldPoints
  lab_form

theorem cert_NewPoints (d : Datum H τ x) (k : Numeric H τ a) (w : Datum H τ z) :
    Ground H τ (fun s => NewPoints t (x s) (a s) (z s)) := by
  unfold NewPoints
  lab_form

theorem cert_Update {r : X → Obj D} (p : Datum H τ r) (d : Datum H τ x) (k : Numeric H τ a)
    (u : Datum H τ y) (w : Datum H τ z) :
    Statement H τ (fun v _ b s => Update t v b (r s) (x s) (a s) (y s) (z s)) := by
  exact ((cert_Step (t:=t) (cert_sheet d) k (cert_sheet u) (cert_sheet w)).and
    ((cert_Visible t p w).and ((cert_LowerCopy t d k u w).and
      ((cert_OldPoints t d k w).and (cert_NewPoints t d k w))))).congr
    fun _ _ _ _ _ _ => (update_iff _).symm

#print axioms cert_Update
end GapStudy.ThreeSort.Local.Obj.Lab
