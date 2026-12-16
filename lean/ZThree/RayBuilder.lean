import ZThree.ObjectLists

/-! The expression computing the next ray map looks only at
the already given edge graph and the preceding part of the ray
table. It is a ground term. -/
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

open scoped Classical

theorem choose_data {Q : X → Prop} {o : ∀ x, Decidable (Q x)}
    (d : Rigid H τ Q) (a : Datum H τ x) (b : Datum H τ y) :
    Datum H τ (fun z => @ite _ (Q z) (o z) (x z) (y z)) := by
  refine Datum.from_graph ?_ ?_ ?_
  · intro z h
    split
    · exact a.owned _ h
    exact b.owned _ h
  · intro S l k z h
    split
    · exact a.bound l k _ h
    exact b.bound l k _ h
  have h := Datum.snd H τ
  refine ((d.fst.and (Rigid.eq a.fst h)).or (d.fst.neg.and (Rigid.eq b.fst h))).congr ?_
  intro z
  split <;> tauto

theorem numeric_ite (p : Numeric H τ a) (q : Numeric H τ b)
    (d : Datum H τ x) (e : Datum H τ y) :
    Datum H τ (fun z => if a z=b z then x z else y z) :=
  choose_data ((Rigid.eq p q).congr fun _ => (nat_inj D).eq_iff) d e

noncomputable def rayValue (d g : Obj D) (i j : M.N) :=
  if Arith.Moves.e A (sheet d) j=i then J d j else
    Branch.chain (valOf g (addr D i (Arith.Moves.p A (sheet d) j))) (J d j)

theorem cert_rayValue [_root_.Countable M.R] [_root_.Countable M.F]
    (d : Datum H τ x) (g : Datum H τ y) (p : Numeric H τ a) (q : Numeric H τ b) :
    Datum H τ (fun z => rayValue t (x z) (y z) (a z) (b z)) := by
  have h := numeric_ite (cert_e (t:=t) (cert_sheet d) q) p (cert_J d q)
    (cert_chain (g.val (cert_addr p (cert_p (t:=t) (cert_sheet d) q))) (cert_J d q))
  exact h

def Filled (d : Obj D) (n : M.N) (g : Obj D) :=
  Writes (fun ij : (A).N × (A).N => addr D ij.1 ij.2)
    (fun ij => ij.2 < n ∧ Ray A (sheet d) 0 ij.1 ij.2)
    (fun ij => rayValue t d g ij.1 ij.2) g

theorem filled_iff (d : Obj D) (n : M.N) (g : Obj D) :
    Filled t d n g ↔ (∀ z, mem z g → ∃ i j : (A).N, (j < n ∧ Ray A (sheet d) 0 i j) ∧
      z=pair (addr D i j) (rayValue t d g i j)) ∧
      ∀ i j : (A).N, (j < n ∧ Ray A (sheet d) 0 i j) →
        At g (addr D i j) (rayValue t d g i j) := by
  rw [Filled,Writes.iff]
  refine and_congr (forall_congr' fun _ => imp_congr_right fun _ => pair_of_numbers) ?_
  exact ⟨fun h _ _ => h (_,_),fun h p => h p.1 p.2⟩

theorem cert_Filled [_root_.Countable M.R] [_root_.Countable M.F]
    (p : Datum H τ x) (i : Numeric H τ a) (g : Datum H τ y) :
    Ground H τ (fun z => Filled t (x z) (a z) (y z)) := by
  simp only [filled_iff]
  lab_form

#print axioms cert_Filled
end GapStudy.ThreeSort.Local.Obj.Lab
