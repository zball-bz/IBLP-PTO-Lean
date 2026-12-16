import ZThree.Construction
import PanelRoot.Transfer
import JointNext.Upper

/-! Everything except the finite numerical construction can be read
off one derivation per child. The program separating consecutive
fragments below is obtained from a child reaching the earlier
rank, with the nonuniform lower-bound construction. -/
namespace GapStudy.Joint
open ThreeSort ThreeSort.Arithmetic Fragments History
open ThreeSort.Local ThreeSort.Local.Obj.Lab ThreeSort.Local.Arith.Moves
open IBLP IBLP.Shift IBLP.WF030

def rowFamily : Prop :=
  ∀ (A : Arith.World) (j u : ℕ), ∃ h a s, Build A (j+1) h a s ∧
    initial A (Arith.diagram A (op (op D (j+2)) u)) (raw A s)

theorem rowFamily.read (family : rowFamily) (j : ℕ) : Reads (j+1) (point j) :=
  CompleteBuild.reads (complete_build j) build_live (fun A => family A j)

theorem rowFamily.level (family : rowFamily) (j : ℕ) :
    size Primitive.reading (Tagged.T (j+1)) = R (point j) ∧
    size convention (Tagged.T (j+1)) = R (point j) :=
  fragment_from_reading (family.read j)

theorem rowFamily.total (family : rowFamily) :
    size Primitive.reading Tagged.Z = R D ∧ size convention Tagged.Z = R D :=
  total_from_reading fun j => ⟨j,family.read j⟩

theorem ordered_points : StrictMono (fun j => R (point j)) := by
  apply strictMono_nat_of_lt_succ
  intro j
  refine proper_lt (sound030.next (j+1+2)) (sound030.nested (Nat.le_succ (j+2))) ?_
  change IBLP.Shift.TR.seed j≠IBLP.Shift.TR.seed (j+1)
  intro e
  have t := IBLP.Shift.TR.slot_mono (j+2)
  rw [←IBLP.Shift.TR.seed_len j,←IBLP.Shift.TR.seed_len (j+1),e] at t
  exact lt_irrefl _ t

theorem rowFamily.separates (family : rowFamily) {j k : ℕ} (p : j<k) :
    ∃ Q : Primitive.Presented, proven Primitive.reading (Tagged.T (k+1)) Q ∧
      ¬proven Primitive.reading (Tagged.T (j+1)) Q ∧
      R (point j)<Q.otp ∧ Q.otp<R (point k) := by
  obtain ⟨u,h,_⟩ := lt_step (sound030.next (k+2)) (ordered_points p)
  obtain ⟨Q,t,b⟩ := per_child (sound030.next _) (family.read k) u
  have z : R (point j)<Q.otp := h.trans_lt b
  exact ⟨Q,t,fun e => z.not_ge (finite_bound j Q e).le,z,finite_bound k Q t⟩

#print axioms rowFamily.read
#print axioms rowFamily.level
#print axioms rowFamily.total
#print axioms ordered_points
#print axioms rowFamily.separates
end GapStudy.Joint
