import ZThree.LabReport

/-! One challenge, with the literal supplier and the requirement
on the last outgoing graph. The supplier uses its own local top.
At the surrounding top the positive test is recorded in the
request relation for the trace. -/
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

variable {v : Generic W K P} {φ : Query}
noncomputable section
open scoped Classical

def replaceAt (a b x : Obj D) :=
  if x=a then b else x

omit [OrderedBasis D] in
@[simp] theorem replaced (a b : Obj D) : replaceAt a b a=b := by simp [replaceAt]
omit [OrderedBasis D] in
theorem retained {c : Obj D} (m : u≠c) : replaceAt c s u=u := if_neg m

theorem cert_replaceAt (p : Datum H τ x) (q : Datum H τ y) (e : Datum H τ z) :
    Datum H τ (fun a => replaceAt (x a) (y a) (z a)) := by
  refine Datum.from_graph ?_ ?_ ?_
  · intro a m
    unfold replaceAt
    split
    · exact q.owned _ m
    exact e.owned _ m
  · intro S l b a m
    unfold replaceAt
    split
    · exact q.bound l b _ m
    exact e.bound l b _ m
  have h : Rigid H (extra τ) (fun u =>
      (z u.1=x u.1 ∧ y u.1=u.2) ∨ (z u.1≠x u.1 ∧ z u.1=u.2)) := by
    lab_form
  exact h.congr fun _ => by unfold replaceAt;split <;> tauto

def cutAt (d : Obj D) (k : (A).N) := pos d (Arith.Moves.P A k)
def cutSlot (d : Obj D) (k : (A).N) :=
  natObj D (Arith.Moves.slot A (sheet d) (Arith.Moves.P A k))

structure Offered (d : Obj D) (k : (A).N) (u : Obj D) : Prop where
  gate : Gate A k (sheet d)
  supply : Supply A k (sheet d) (sheet u)
  points : ∀ i, Arith.Moves.on A (sheet d) i → i < Arith.Moves.P A k →
    replaceAt (top D) (cutAt t d k) (pos u (Arith.Moves.φ A k i))=pos d i
  graphs : ∀ i, Arith.Moves.on A (sheet d) i → i < Arith.Moves.P A k → hot A (sheet d) i →
    rayAt u (Arith.Moves.e A (sheet d) i) (Arith.Moves.φ A k i)=J d i
  limited : hot A (sheet u) (tip A (sheet u)) →
    Limited (J d (Arith.Moves.q A (sheet d) (Arith.Moves.P A k))) (J u (tip A (sheet u)))

def Call (v : Generic W K P) (G : Obj D) (θ : Query) (flags d : Obj D) (k : (A).N) (u : Obj D) :=
  Offered t d k u ∧
    ((cutAt t d k=top D ∧ At flags (cutSlot t d k) u) ∨
      (cutAt t d k≠top D ∧ v.marking (G:=G) θ (cutAt t d k) (cutSlot t d k) u))

end

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem cert_cutAt (p : Datum H τ x) (q : Numeric H τ a) :
    Datum H τ (fun z => cutAt t (x z) (a z)) := by
  unfold cutAt
  lab_form

theorem cert_cutSlot (p : Datum H τ x) (q : Numeric H τ a) :
    Datum H τ (fun z => cutSlot t (x z) (a z)) := by
  unfold cutSlot
  lab_form

theorem cert_Offered (p : Datum H τ x) (q : Numeric H τ a) (h : Datum H τ y) :
    Ground H τ (fun z => Offered t (x z) (a z) (y z)) := by
  have d : Ground H τ (fun l => Gate A (a l) (sheet (x l)) ∧
      Supply A (a l) (sheet (x l)) (sheet (y l)) ∧
      (∀ i, Arith.Moves.on A (sheet (x l)) i → i < Arith.Moves.P A (a l) →
        replaceAt (top D) (cutAt t (x l) (a l)) (pos (y l) (Arith.Moves.φ A (a l) i))=pos (x l) i) ∧
      (∀ i, Arith.Moves.on A (sheet (x l)) i → i < Arith.Moves.P A (a l) →
        hot A (sheet (x l)) i → rayAt (y l) (Arith.Moves.e A (sheet (x l)) i)
          (Arith.Moves.φ A (a l) i)=J (x l) i) ∧
      (hot A (sheet (y l)) (tip A (sheet (y l))) →
        Limited (J (x l) (Arith.Moves.q A (sheet (x l)) (Arith.Moves.P A (a l))))
          (J (y l) (tip A (sheet (y l)))))) := by lab_form
  exact Ground.cast d fun _ _ =>
    ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,
      fun v => ⟨v.gate,v.supply,v.points,v.graphs,v.limited⟩⟩

theorem cert_Call (m : Datum H τ z) (p : Datum H τ x) (q : Numeric H τ a) (h : Datum H τ y) :
    Statement H τ (fun v θ _ l => Call t v G θ (z l) (x l) (a l) (y l)) := by
  unfold Call
  lab_form

#print axioms cert_Call
end GapStudy.ThreeSort.Local.Obj.Lab
