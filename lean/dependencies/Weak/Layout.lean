import Weak.Anchor

/-! The 35-row upper comparison diagram. These are finite data in
the actual rule, independently of the general Score-to-iBLP argument.
The paths in this file start at 02. -/
namespace IBLP.Shift.Weak
open WF030

def compareWord : List ℕ := [2,3,2,0,2,1,1,1]
def upper : Diagram := run op IBLP.B compareWord
def cap : Diagram := run op IBLP.B [2,3,2]
def window : Diagram := run op IBLP.B [2,3,2,0,2]
def oldUpper : Diagram := run op IBLP.B [2,3,4]

def climb (X : Diagram) : Nat → Nat → List Nat
 | 0, _ => []
 | _+1, 0 => [0]
 | n+1, i+1 => climb X n (line X (i+1)).father ++ [i+1]

def spine := [0,1,2,3,4,5,8,12,13,14,15,16,19,23,24,25,26,27,30,34,35]
def cells (X : Diagram) := ([13,14,15,24,25,26,35] : List ℕ).map (line X)
def labels : Diagram := [
   ⟨4,[0,1,2,3,8,12,13],[12]⟩,
   ⟨5,[0,1,2,3,4,8,12,13,14],[12,13]⟩,
   ⟨6,[0,1,2,3,4,5,8,12,13,14,15],[12,13,14]⟩,
   ⟨4,[8,12,13,14,19,23,24],[23]⟩,
   ⟨5,[0,1,2,3,4,19,23,24,25],[23,24]⟩,
   ⟨6,[0,1,2,3,4,5,19,23,24,25,26],[23,24,25]⟩,
   ⟨1,[30,34,35],[]⟩]

theorem address_upper : fromLimit 0 [2,2,3,2,0,2,1,1,1]=upper := rfl
theorem upper_path : Path IBLP.D upper := below_run Path.belowB compareWord

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem data : upper.length=35 ∧ climb upper 36 upper.length=spine ∧ cells upper=labels := by
  cbv

set_option maxRecDepth 4500
set_option maxHeartbeats 2500000
theorem Bpath (u : List ℕ) : Path IBLP.D (run op IBLP.B u) := below_run Path.belowB _

theorem within (u v : List ℕ) (h : run op IBLP.B u ≠ []) (i : ℕ) :
    R (run op IBLP.B (u++(i::v))) < R (run op IBLP.B u) := by
  have p := Bpath u
  have f := sound030.ofPath p
  have a := p.next i (f.always i)
  have b := step_lt (Y:=op _ i) f ⟨h,i,rfl⟩
  have c : Path (op (run op IBLP.B u) i) (run op IBLP.B (u++(i::v))) :=
    (f.next i).paths.mp ⟨v,by rw [run,run,run,List.foldl_append,List.foldl_cons]⟩
  exact (Star.down a c).trans_lt b

theorem new_lt_cap : R upper < R cap := by
  have e : 0<(run op IBLP.B [2,3,2]).length := by cbv
  have h := within [2,3,2] [2,1,1,1] (List.ne_nil_of_length_pos e) 0
  simp only [upper,compareWord,cap,List.cons_append,List.nil_append] at h ⊢
  exact h

theorem cap_lt_old : R cap < R oldUpper := by
  have p : cap <+: oldUpper := by
    have h := (sound030.ofPath (Bpath [2,3])).nested (by decide : 2≤4)
    simp only [cap,oldUpper,run,List.foldl_cons,List.foldl_nil] at h ⊢
    exact h
  have ne : cap.length ≠ oldUpper.length := by
    have a : cap.length=26 := by cbv
    have b : oldUpper.length=48 := by cbv
    rw [a,b];decide
  exact proper_lt (sound030.ofPath (Bpath _)) p (fun e => ne (congrArg List.length e))

theorem q_below : R q < R upper := by
  let W := run op IBLP.B [2,2]
  have sub : W <+: upper := List.prefix_iff_eq_take.mpr (by unfold W;cbv)
  have len : W.length=11 := by unfold W;cbv
  have u := proper_lt (sound030.ofPath upper_path) sub (fun h =>
    (show W.length ≠ upper.length by rw [len,data.1];decide) (congrArg List.length h))
  have p := Bpath [2,2]
  have v : Path W q := by
    apply (sound030.ofPath p).paths.mp
    refine ⟨[0,0] ++ List.replicate 8 1 ++ [2] ++ List.replicate 7 1,?_⟩
    have a := (Star.shortest Path.belowB Star.tested).1
    have b : Star.fromB = [2,2] ++ ([0,0] ++ List.replicate 8 1 ++ [2] ++ List.replicate 7 1) := rfl
    rw [b,run,List.foldl_append] at a
    exact a
  exact (Star.down p v).trans_lt u

theorem transfer_if (iBLP_simulation : OneY.Weak.price OneY.Weak.access ≤ R upper)
    (w : Ordinal.{0}) (reported : w=OneY.PairPTO.rho OneY.Star.a) :
    w<R upper ∧ R upper<R cap ∧ R cap<R oldUpper :=
  ⟨(between reported).2.2.1.trans_le iBLP_simulation,new_lt_cap,cap_lt_old⟩

#print axioms data
#print axioms q_below
#print axioms transfer_if
end IBLP.Shift.Weak
