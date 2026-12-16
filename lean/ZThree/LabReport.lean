import ZThree.LabLegal

/-! Reflection requests with hereditarily finite keys. The empty
key fixes the skeleton. Tags distinguish flags, positions, maps
and composite maps along nonempty rays. -/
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

open Terms
noncomputable section

def address (D : Basis M) [OrderedBasis D] (k : ℕ) (i : M.N) :=
  pair (tag D k) (natObj D i)
def rayKey (D : Basis M) [OrderedBasis D] (i j : M.N) :=
  pair (tag D 3) (addr D i j)

theorem cert_address (k : ℕ) (a' : Numeric H τ a) :
    Datum H τ (fun z => address D k (a z)) := (Datum.tag k).pair a'
theorem cert_rayKey (p : Numeric H τ a) (q : Numeric H τ b) :
    Datum H τ (fun z => rayKey D (a z) (b z)) :=
  (Datum.tag 3).pair (cert_addr p q)

def Prescribes (c k y : Obj D) := ∀ u, before u c → At c k u → u=y

theorem cert_Prescribes (p : Datum H τ x) (q : Datum H τ y) (r : Datum H τ z) :
    Ground H τ (fun u => Prescribes (x u) (y u) (z u)) := by
  unfold Prescribes
  lab_form

structure Report (c d : Obj D) : Prop where
  skeleton : At c (top D) (natObj D (sheet d))
  flag : ∀ i, Arith.Moves.on A (sheet d) i →
    (At c (address D 0 i) (tag D 1) ↔ pos d i=top D)
  pin : ∀ i, Arith.Moves.on A (sheet d) i →
    Prescribes c (address D 1 i) (pos d i)
  line : ∀ i, Arith.Moves.on A (sheet d) i → hot A (sheet d) i →
    Prescribes c (address D 2 i) (J d i)
  composite : ∀ i j, Ray A (sheet d) 0 i j →
    Prescribes c (rayKey D i j) (rayAt d i j)

end

theorem cert_Report (p : Datum H τ x) (q : Datum H τ y) :
    Ground H τ (fun z => Report t (x z) (y z)) := by
  have m : Ground H τ (fun z => At (x z) (top D) (natObj D (sheet (y z))) ∧
      (∀ i, Arith.Moves.on A (sheet (y z)) i →
        (At (x z) (address D 0 i) (tag D 1) ↔ pos (y z) i=top D)) ∧
      (∀ i, Arith.Moves.on A (sheet (y z)) i →
        Prescribes (x z) (address D 1 i) (pos (y z) i)) ∧
      (∀ i, Arith.Moves.on A (sheet (y z)) i → hot A (sheet (y z)) i →
        Prescribes (x z) (address D 2 i) (J (y z) i)) ∧
      ∀ i j, Ray A (sheet (y z)) 0 i j →
        Prescribes (x z) (rayKey D i j) (rayAt (y z) i j)) := by lab_form
  exact Ground.cast m fun _ _ =>
    ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.skeleton,h.flag,h.pin,h.line,h.composite⟩⟩

theorem request_written (H : Gauge W K P G) :
    Statement H (Triple D) (fun _ _ _ z => Report t z.1.2 z.2) :=
  cert_Report t (Datum.snd _ _).fst (Datum.snd _ _)

#print axioms request_written
end GapStudy.ThreeSort.Local.Obj.Lab
