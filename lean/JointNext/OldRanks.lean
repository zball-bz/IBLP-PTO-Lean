/-
Adapted from OneYTruth/Gap/RankTransfer.lean by Phyrion1343/WO-PTO-Lean
b4dc2463930f30eea58652e6055ad94e9380e1be, Apache-2.0, see ../LICENSE-WO-PTO-Lean.
Changes: only old subsets are used to establish the minimum principle.
The resulting rank is then applied to arbitrary ambient subsets.
-/
import JointNext.OldArithmetic

namespace GapStudy.Joint.Old
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Reduct Thin Readback Function
open OldInduction (old)
open NatPlus (wObj)
open GapStudy.Fragments GapStudy.ThreeSort.Inner
variable {U : Type} {V : ℕ → U → U → Prop} (H : HeadData V)

theorem collapse (p : BareRun.Binary) (L : Num V → Num V → Prop)
    (defn : ∀ x y, p.eval (part V) (wObj H) (old H x) (old H y) ↔ L x y)
    (h : Minima (sets H) L) :
    Nonempty ((HeadBackground.inner H (Equiv.refl _)).Collapse L) := by
  obtain ⟨r,e⟩ := TestGraphs.relation H.model p (wObj H)
  have edge (i j : Num V) :
      Graph.Entry (part V) r (old H i) (old H j) ↔ L i j := by
    rw [e,and_iff_right (NatPlus.mem H i),and_iff_right (NatPlus.mem H j),defn]
  have m : SetRank.Min (part V) (wObj H) r := by
    rintro s sub ⟨x,hx⟩
    obtain ⟨i,rfl⟩ := NatPlus.numbers H x (sub _ hx)
    obtain ⟨j,mj,b⟩ := h (readR H s) ⟨s,sub,rfl⟩ ⟨i,hx⟩
    refine ⟨old H j,mj,?_⟩
    intro z hz l
    obtain ⟨k,rfl⟩ := NatPlus.numbers H z (sub _ hz)
    exact b k ((edge _ _).mp l) hz
  obtain ⟨f,b,t,u⟩ := SetRank.collapse H.model m
  refine ⟨f,b,?_,?_⟩
  · intro i
    obtain ⟨z,hz,k⟩ := t _ (NatPlus.mem H i)
    exact ⟨z,hz,(HeadBackground.row H (Equiv.refl _) _ _ _).mpr k⟩
  intro i y hy z
  have k := (HeadBackground.row H (Equiv.refl _) _ _ _).mp hy
  apply (u (old H i) y k z).trans
  rw [BareRun.exists_num]
  exact exists_congr fun n => and_congr (edge n i) (HeadBackground.row H (Equiv.refl _) f n z).symm

theorem outward {d : Option ℕ} {r : ℕ}
    (t : Descent.OnDomain (Eliminate.relation H) (sets H) d r) :
    Descent.OnDomain (Eliminate.relation H) (Reals V) d r := by
  letI := numbers H
  have m := arithmetic H
  have mi := minima m (Declared.induction m t)
  obtain ⟨k⟩ := collapse H _ _ (RankTransfer.reads H d r) mi
  have z := (HeadBackground.inclusion H (Equiv.refl _)).lift (D:=Reals V) k
    (fun _ e => HeadBackground.represents _ _ e)
  apply (Descent.restrict_iff (Bare.Reglue.arithmetic H) d r).mp
  intro P e g
  exact z P e fun x step => g x fun y l => step y ((Declared.within l.1 l.2.1).mpr l.2.2)

theorem from_z2 {q : Declared.Order} (h : proven rec₂ Z2 q) : Bare.Holds H q := by
  letI := numbers H
  have m := arithmetic H
  have v := sound (show Derives aca₀ Z2 (Descent.declaredWO q.dom q.rel) from h) m.base
    (z2_models.mpr (full H))
  obtain ⟨X,s⟩ := exists_set H
  obtain ⟨x⟩ := numbers H
  obtain ⟨l,a⟩ := (Descent.declared_real m q.dom q.rel).mp (v (fun _ => x) (fun _ => X) (fun _ => s))
  exact ⟨l,outward H a⟩

theorem first {q : Declared.Order} (h : proven rec₂ Z2 q) :
    Bare.proves (Bare.minus 1) q :=
  (Bare.minus_iff _ _).mpr fun M _ => from_z2 M.toHeadData h

#print axioms first
end GapStudy.Joint.Old
