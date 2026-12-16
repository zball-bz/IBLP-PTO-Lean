import Weak.Layout
import Weak.Twin
import Weak.Last

/-! The two diagrams used for the sharper upper estimate. Their
ranks are compared in the order actually generated from D. -/
namespace IBLP.Shift.Weak
open WF030
def shortWord := [2,3,2] ++ List.replicate 9 (0:ℕ)
def thinWord := shortWord ++ ([2,1,1,2] ++ List.replicate 17 (0:ℕ))
def ceiling := run op IBLP.B shortWord
def thin := run op IBLP.B thinWord
def lower16 := op (run op IBLP.B [2,3]) 1
def narrowSpine := [0,1,2,3,4,5,8,12,13,14,15,16,17,18,19,20,21]
def core : Diagram := [
   ⟨3,[0,1,2,8,12],[]⟩,
   ⟨4,[0,1,2,3,8,12,13],[12]⟩,
   ⟨5,[0,1,2,3,4,8,12,13,14],[12,13]⟩,
   ⟨6,[0,1,2,3,4,5,8,12,13,14,15],[12,13,14]⟩,
   ⟨3,[8,12,13,15,16],[]⟩,
   ⟨4,[0,1,2,3,15,16,17],[16]⟩,
   ⟨5,[0,1,2,3,4,15,16,17,18],[16,17]⟩,
   ⟨6,[0,1,2,3,4,5,15,16,17,18,19],[16,17,18]⟩,
   ⟨1,[19,20],[]⟩,⟨1,[19,20,21],[]⟩]
theorem thin_path : Path IBLP.D thin := Bpath _
theorem ceiling_path : Path IBLP.D ceiling := Bpath _
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

theorem key_lines : thin.length=21 ∧ climb thin 22 thin.length=narrowSpine ∧
    thin.drop 11=core ∧ ceiling.length=17 ∧ lower16.length=16 := by
  cbv
  exact ⟨rfl,trivial⟩

theorem compare : R lower16 < R thin ∧ R thin < R ceiling ∧ R ceiling < R upper := by
  have a : lower16 <+: thin := List.prefix_iff_eq_take.mpr (by cbv)
  have b : ceiling <+: upper := List.prefix_iff_eq_take.mpr (by cbv)
  obtain ⟨t,_,_,e,f⟩ := key_lines
  refine ⟨proper_lt (sound030.ofPath thin_path) a (fun h => ?_),?_,
    proper_lt (sound030.ofPath upper_path) b (fun h => ?_)⟩
  · rw [h,t] at f;contradiction
  · exact within shortWord ([1,1,2] ++ List.replicate 17 0)
      (List.ne_nil_of_length_pos (e ▸ (by decide : 0<17))) 2
  · rw [h,data.1] at e;contradiction

theorem q_to_thin : R q < R thin := by
  let W := run op IBLP.B [2,2]
  have sub : W <+: lower16 := List.prefix_iff_eq_take.mpr (by unfold W;cbv)
  have len : W.length=11 := by unfold W;cbv
  have p : Path IBLP.D lower16 := Bpath [2,3,1]
  have u := proper_lt (sound030.ofPath p) sub (fun h =>
    (show W.length ≠ lower16.length by rw [len,key_lines.2.2.2.2];decide) (congrArg List.length h))
  have v : Path W q := by
    apply (sound030.ofPath (Bpath [2,2])).paths.mp
    refine ⟨[0,0] ++ List.replicate 8 1 ++ [2] ++ List.replicate 7 1,?_⟩
    have a := (Star.shortest Path.belowB Star.tested).1
    have b : Star.fromB = [2,2] ++ ([0,0] ++ List.replicate 8 1 ++ [2] ++ List.replicate 7 1) := rfl
    rw [b,run,List.foldl_append] at a
    exact a
  exact (Star.down (Bpath [2,2]) v).trans_lt (u.trans compare.1)

theorem result_if (w : Ordinal.{0}) (reported : w=OneY.PairPTO.rho OneY.Star.a)
    (simulation : OneY.Weak.price OneY.Weak.Twin.ok ≤ R thin)
    (marked : R (joint 0)<w) :
    R (joint 0) < w ∧ w < R thin ∧ R thin < R ceiling ∧ R ceiling < R upper ∧
    (∃! T, Path IBLP.D T ∧ R T=w ∧ joint 0 <+: T ∧ 5<T.length) := by
  have wlt : w < R thin := reported.trans_lt (OneY.Weak.Twin.small_rank.trans_le simulation)
  have end_h : R upper < R IBLP.B := within [] [3,2,0,2,1,1,1] (by decide) 2
  exact ⟨marked,wlt,compare.2.1,compare.2.2,
    join_pin 0 w marked (((wlt.trans compare.2.1).trans compare.2.2).trans end_h)⟩

#print axioms key_lines
#print axioms compare
#print axioms q_to_thin
#print axioms result_if
end IBLP.Shift.Weak
