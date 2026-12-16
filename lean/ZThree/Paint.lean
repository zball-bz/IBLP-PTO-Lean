import ZThree.BoardRebase

/-! Actual boards use honest positions, including the value of
the external endpoint. A pending edge does not have an intrinsic
target, so its last two bounds are stated in the separate RoomFor
predicate. -/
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


def RankLt (p : Obj D) (i : M.N) (c r : Obj D) :=
  before p c ∨ p=c ∧ mem (natObj D i) r

def Follows (d : Obj D) (i j : M.N) :=
  (Arith.Moves.slot A (sheet d) j=0 → before (pos d i) (pos d j)) ∧
  (Arith.Moves.slot A (sheet d) j≠0 → pos d i=pos d j)

structure Paint (v : Generic W K P) (d : Obj D) : Prop where
  base : Board t d
  selected : ∀ i, Arith.Moves.on A (sheet d) i → v.position (pos d i)
  sorted : ∀ i j, edge A (sheet d) i j → Follows t d i j
  relay : ∀ i, Arith.Moves.on A (sheet d) i → hot A (sheet d) i →
    Pass v (pos d (Arith.Moves.e A (sheet d) i))
      (pos d (Arith.Moves.p A (sheet d) i)) (pos d i) (J d i)
  full : ∀ i, Arith.Moves.on A (sheet d) i → hot A (sheet d) i →
    AllBelow (pos d (rho A (sheet d) i)) (rayAt d (rho A (sheet d) i) i)
  given : ∀ i j, edge A (sheet d) i j → hot A (sheet d) i →
    Held (pos d (Arith.Moves.e A (sheet d) i)) (pos d j) (J d i)

structure RoomFor (c r d : Obj D) : Prop where
  ranks : ∀ i, Arith.Moves.on A (sheet d) i →
    RankLt (pos d i) (Arith.Moves.slot A (sheet d) i) c r
  arrows : ∀ i, Arith.Moves.on A (sheet d) i → hot A (sheet d) i →
    Held (pos d (Arith.Moves.e A (sheet d) i)) c (J d i)

def Cert (v : Generic W K P) (G : Obj D) (θ : Query) (c r d : Obj D) :=
  ∃ w, before w c ∧ v.marking (G:=G) θ c r w ∧ d=actualCode c w

theorem cert_RankLt (m : Datum H τ x) (p : Numeric H τ a) (k : Datum H τ y)
    (r : Datum H τ z) : Ground H τ (fun u => RankLt (x u) (a u) (y u) (z u)) := by
  unfold RankLt
  lab_form

theorem cert_Cert (p : Datum H τ x) (q : Datum H τ y) (r : Datum H τ z) :
    Statement H τ (fun v θ _ u => Cert v G θ (x u) (y u) (z u)) := by
  unfold Cert
  lab_form

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem cert_Follows (m : Datum H τ x) (p : Numeric H τ a) (k : Numeric H τ b) :
    Ground H τ (fun z => Follows t (x z) (a z) (b z)) := by
  unfold Follows
  lab_form

theorem cert_RoomFor (m : Datum H τ x) (p : Datum H τ y) (k : Datum H τ z) :
    Ground H τ (fun u => RoomFor t (x u) (y u) (z u)) := by
  have e : Ground H τ (fun u =>
      (∀ i, Arith.Moves.on A (sheet (z u)) i →
        RankLt (pos (z u) i) (Arith.Moves.slot A (sheet (z u)) i) (x u) (y u)) ∧
      ∀ i, Arith.Moves.on A (sheet (z u)) i → hot A (sheet (z u)) i →
        Held (pos (z u) (Arith.Moves.e A (sheet (z u)) i)) (x u) (J (z u) i)) := by lab_form
  exact Ground.cast e fun _ _ => ⟨fun d => ⟨d.1,d.2⟩,fun d => ⟨d.ranks,d.arrows⟩⟩

#print axioms cert_Cert
#print axioms cert_RoomFor
omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem paint_iff {v : Generic W K P} :
    Paint t v d ↔ (Board t d) ∧
    (∀ i, Arith.Moves.on A (sheet d) i → v.position (pos d i)) ∧
    (∀ i j, edge A (sheet d) i j → Follows t d i j) ∧
    (∀ i, Arith.Moves.on A (sheet d) i → hot A (sheet d) i →
    Pass v (pos d (Arith.Moves.e A (sheet d) i))
      (pos d (Arith.Moves.p A (sheet d) i)) (pos d i) (J d i)) ∧
    (∀ i, Arith.Moves.on A (sheet d) i → hot A (sheet d) i →
    AllBelow (pos d (rho A (sheet d) i)) (rayAt d (rho A (sheet d) i) i)) ∧
    (∀ i j, edge A (sheet d) i j → hot A (sheet d) i →
    Held (pos d (Arith.Moves.e A (sheet d) i)) (pos d j) (J d i)) :=
  ⟨fun e => ⟨e.base,e.selected,e.sorted,e.relay,e.full,e.given⟩,fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩⟩

theorem cert_Paint (m : Datum H τ x) :
    Statement H τ (fun v _ _ z => Paint t v (x z)) := by
  simp only [paint_iff]
  lab_form

#print axioms cert_Paint
end GapStudy.ThreeSort.Local.Obj.Lab
