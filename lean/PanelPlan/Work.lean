import PanelPlan.Part

namespace GapStudy.Chart
open IBLP IBLP.Shift Encodable ThreeSort.Local Arith Arith.Moves
noncomputable section
variable {X Y Z : Diagram} {k : IBLP.WF030.Block} {a b c h m n i j u v x y z L s t r : ℕ} {F J : ℕ → ℕ}
local notation "A" => genuine


theorem old_shut (a0 : Anchor A s a) : shut A s a (tip A s) :=
  fun _ p l _ b => a0.blue _ p l (a0.live.1.stem.begins _ p b)

namespace Part
variable (f : Part s X m F)
local notation "Y" => encode X
local notation "R" => laterRow A s Y
include f

theorem parent : father A (R 0)=tip A s := by
  rw [line,father_std,read_code]
  exact (f.deck.single (f.deck.form 0 (Nat.zero_le _)).stop).2.2

omit f in
theorem first_work {B : World} {s a u r : B.N}
    (p : Start B s a u r) (pr : father B r=tip B s) (ready : Form B s r)
    (only : ∀ x y z, Arith.Moves.Cell B r x y z → x=a ∧ y=u ∧ z=tip B s)
    (z : slot B s a=0) (b1 : slot B s u=1)
    (e : edge B s a u) (g : edge B s (pivot B r) (center B r))
    (v : Anchor B s (tip B s)) (cut : ¬Arith.Moves.start B s a)
    (w : shut B s a (tip B s)) : Work B s r := by
  have l := v.live.1.stem
  have b : ¬Arith.Moves.start B s u :=
    fun q => (pos_one B).ne' (b1.symm.trans (l.begins _ e.right q))
  refine ⟨ready,?_,g,pr,by rw [p.left,z],?_,?_,?_,fun t => (v.cold t).elim,?_,?_⟩
  · intro x y k c
    obtain ⟨rfl,rfl,_⟩ := only _ _ _ c
    exact e
  · rw [p.left,p.piv];exact shut.single l e b
  · rw [p.first];exact fun _ _ a b => (a.not_ge b).elim
  · rw [p.left,p.first];exact fun _ => w
  · intro x y q c
    obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ c
    exact ⟨l.top,v.zero.trans z.symm,iff_of_false v.closed cut⟩
  intro x y q c r
  have t := (only _ _ _ c).2.1
  exact ((pos_one B).ne' (b1.symm.trans ((congrArg _ t.symm).trans r))).elim

theorem work (z : slot A s (F 0)=0) (u : slot A s (F 1)=1)
    (e : edge A s (F 0) (F 1)) (g : edge A s (F 1) (F 2))
    (v : Anchor A s (tip A s)) (a : ¬Arith.Moves.start A s (F 0)) (w : shut A s (F 0) (tip A s)) :
    Work A s (R 0) := by
  have h := f.eq (Nat.zero_le m)
  exact first_work f.start f.parent ⟨f.start.literal,scene_first (m:=m) f.live (by rw [add_std];exact f.scene),f.start.large⟩
    (fun _ _ _ => f.single) z u e (by rw [h.1,h.2.1];exact g) v a w

theorem same (w : Live A t) (u : raw A t=raw A s) (g : tip A t=tip A s) :
    Part t X m F := by
  have a : table t=table s := congrArg History.diagram u
  have b : lengthAt t=lengthAt s := by rw [lengthAt,lengthAt,a]
  exact ⟨w,f.actual,by rw [a];exact f.base,by rw [b];exact f.length,
    by rw [b,g];exact f.deck⟩

end Part
#print axioms Part.work

end
end GapStudy.Chart

