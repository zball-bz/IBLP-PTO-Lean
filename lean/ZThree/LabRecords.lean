import ZThree.LabBoards

/-! A finite table has no unused entries. Its domain need not
contain all addresses. This convention also fixes the exact set
code for the table of ray composites. -/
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

variable {I : Type} {key f e : I → Obj D} {L : I → Prop}

def Writes (key : I → Obj D) (L : I → Prop) (f : I → Obj D) (g : Obj D) :=
  ∀ z, mem z g ↔ ∃ i, L i ∧ z=pair (key i) (f i)

theorem Writes.iff :
    Writes key L f g ↔ (∀ z, mem z g → ∃ i, L i ∧ z=pair (key i) (f i)) ∧
      ∀ i, L i → At g (key i) (f i) := by
  exact ⟨fun h => ⟨fun _ => (h _).mp,fun i l => (h _).mpr ⟨_,l,rfl⟩⟩,
    fun h z => ⟨h.1 z,fun ⟨i,l,d⟩ => d.symm ▸ h.2 i l⟩⟩

theorem Writes.entry (m : Writes key L f g) {i} (t : L i) : At g (key i) (f i) :=
  (m _).mpr ⟨_,t,rfl⟩

theorem Writes.read (m : Writes key L f g) (c : Injective key) {i : I} :
    At g (key i) u ↔ L i ∧ f i=u := by
  refine ⟨?_,fun ⟨q,r⟩ => r ▸ m.entry q⟩
  intro k
  obtain ⟨j,l,e⟩ := (m _).mp k
  obtain ⟨w,h⟩ := pair_injective e
  obtain rfl := c w
  exact ⟨l,h.symm⟩

theorem Writes.value (m : Writes key L f g) (c : Injective key) {i : I} (t : L i) :
    valOf g (key i)=f i :=
  val_unique (m.entry t) fun _ a => (m.read c |>.mp a).2.symm

theorem Writes.unique (m : Writes key L f g) (n : Writes key L e h)
    (q : ∀ i, L i → f i=e i) : g=h := by
  refine extensional fun z => (m z).trans (Iff.trans ?_ (n z).symm)
  exact exists_congr fun i => and_congr_right fun l => by rw [q i l]

theorem Writes.same (m : Writes key L f g) (q : ∀ i, L i → f i=e i) : Writes key L e g :=
  fun z => (m z).trans (exists_congr fun _ => and_congr_right fun l => by rw [q _ l])

theorem Writes.bare (m : Writes key L f g) : Bare g := by
  intro z u
  obtain ⟨_,_,rfl⟩ := (m _).mp u
  exact ⟨_,_,rfl⟩

def Body (d : Obj D) := d=board D (sheet d) (labels d) (arrows d) (rays d)

theorem cert_Body (p : Datum H τ x) : Ground H τ (fun z => Body (x z)) := by
  unfold Body
  lab_form

theorem body_board (n : M.N) : Body (board D n s g h) := by simp [Body]


def Positions (d : Obj D) :=
  Writes (natObj D) (Arith.Moves.on A (sheet d)) (pos d) (labels d)

def Heads (d : Obj D) :=
  Writes (natObj D) (fun i => Arith.Moves.on A (sheet d) i ∧ hot A (sheet d) i) (J d) (arrows d)

def Records (d : Obj D) :=
  Writes (fun ij : (A).N × (A).N => addr D ij.1 ij.2)
    (fun ij => Ray A (sheet d) 0 ij.1 ij.2) (fun ij => rayAt d ij.1 ij.2) (rays d)

omit [OrderedBasis D] in
theorem pair_of_numbers {α : Type} {P : α × α → Prop} :
    (∃ ij, P ij) ↔ ∃ i j, P (i,j) :=
  ⟨fun ⟨⟨i,j⟩,e⟩ => ⟨i,j,e⟩,fun ⟨i,j,e⟩ => ⟨(i,j),e⟩⟩

#print axioms Writes.value
end GapStudy.ThreeSort.Local.Obj.Lab
