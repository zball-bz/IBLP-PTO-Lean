import ZThree.LabRecords

/-! The ray table is checked by its two defining equations. The
finite arithmetic part of a ray is the original pivot chase. -/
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

variable {r : ℕ}

theorem cert_Positions (k : Datum H τ x) :
    Ground H τ (fun z => Positions t (x z)) := by
  have q : Ground H τ (fun u =>
    (∀ z, mem z (labels (x u)) → ∃ i, Arith.Moves.on A (sheet (x u)) i ∧
      z=pair (natObj D i) (pos (x u) i)) ∧
    ∀ i, Arith.Moves.on A (sheet (x u)) i →
      At (labels (x u)) (natObj D i) (pos (x u) i)) := by lab_form
  exact Ground.cast q fun _ _ => Writes.iff.symm

theorem cert_Heads (k : Datum H τ x) :
    Ground H τ (fun z => Heads t (x z)) := by
  simp only [Heads,Writes.iff]
  lab_form

theorem records_iff (d : Obj D) :
    Records t d ↔ (∀ z, mem z (rays d) → ∃ i j, Ray A (sheet d) 0 i j ∧
      z=pair (addr D i j) (rayAt d i j)) ∧
      ∀ i j, Ray A (sheet d) 0 i j → At (rays d) (addr D i j) (rayAt d i j) := by
  rw [Records,Writes.iff]
  refine and_congr (forall_congr' fun _ => imp_congr_right fun _ => pair_of_numbers) ?_
  exact ⟨fun h _ _ => h (_,_),fun h p => h p.1 p.2⟩

theorem cert_Records (k : Datum H τ x) :
    Ground H τ (fun z => Records t (x z)) := by
  simp only [records_iff]
  lab_form


def Computed (d : Obj D) :=
  ∀ i j, Ray A (sheet d) 0 i j →
    (Arith.Moves.e A (sheet d) j=i → rayAt d i j=J d j) ∧
    (Arith.Moves.e A (sheet d) j≠i →
      rayAt d i j=Branch.chain (rayAt d i (Arith.Moves.p A (sheet d) j)) (J d j))

theorem cert_Computed [_root_.Countable M.R] [_root_.Countable M.F] (k : Datum H τ x) :
    Ground H τ (fun z => Computed t (x z)) := by
  unfold Computed
  lab_form

structure Board (d : Obj D) : Prop where
  body : Body d
  live : Live A (sheet d)
  normal : Normalize A (sheet d)
  labels : Positions t d
  arrows : Heads t d
  rays : Records t d
  computed : Computed t d

theorem board_iff : Board t d ↔ Body d ∧ Live A (sheet d) ∧ Normalize A (sheet d) ∧
    Positions t d ∧ Heads t d ∧ Records t d ∧ Computed t d :=
  ⟨fun h => ⟨h.body,h.live,h.normal,h.labels,h.arrows,h.rays,h.computed⟩,
    fun ⟨a,b,c,e,f,g,h⟩ => ⟨a,b,c,e,f,g,h⟩⟩

theorem cert_Board [_root_.Countable M.R] [_root_.Countable M.F] (k : Datum H τ x) :
    Ground H τ (fun z => Board t (x z)) := by
  simp only [board_iff]
  lab_form

#print axioms cert_Board
end GapStudy.ThreeSort.Local.Obj.Lab
