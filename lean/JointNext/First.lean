/-
The order transfer uses the argument of GapNext/OpenTransfer.lean
and OneYTruth/Gap/RankTransfer by Phyrion1343/WO-PTO-Lean,
b4dc2463930f30eea58652e6055ad94e9380e1be, Apache-2.0, see ../LICENSE-WO-PTO-Lean.
Changes: apply it to the first integer theory, with no higher recursion.
-/
import JointNext.OldRanks
import GapNext.RichGround
import GapNext.WeakExact
import Carry.BareOpen
import YNext.Anchors

/-! Same-program comparison of the first integer cut with Z2.
The old-head construction needs no transfinite recursion scheme. -/
namespace GapStudy.Joint
open ThreeSort ThreeSort.Arithmetic ThreeSort.Inner Fragments
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Reduct Thin Bare Bare.Reglue
open SetTree.Build.Relative
open GapNext
variable {M : ThreeSort.Model} {q : Declared.Order}

theorem at_head {U : Type} {V : ℕ → U → U → Prop} (K : Bare.Ground V)
    (p : RankTransfer.Placement K.toHeadData M.pred (Arithmetic.Reals M))
    (m : Numeric M) (pr : Bare.proves (minus 1) q) : WO M q := by
  let H := K.toHeadData
  letI := M.num
  letI : Nonempty (Num V) := ⟨p.e (Classical.arbitrary M.N)⟩
  obtain ⟨s,r⟩ := (plus_iff _ _).mp (lift_proof pr) K (Reglue.first K)
  let f : {x // Descent.inside M.pred q.dom x} →
      {x // Descent.inside (Eliminate.relation H) q.dom x} :=
    fun x => ⟨p.e x.val,(p.agree_dom _ _).mpr x.property⟩
  refine ⟨?_,(min_iff m q).mpr ?_⟩
  · exact {
      irrefl := fun x l => s.irrefl (f x) ((p.agree _ _ _).mpr l)
      trans := fun x y z l k => (p.agree _ _ _).mp
        (s.trans (f x) (f y) (f z) ((p.agree _ _ _).mpr l) ((p.agree _ _ _).mpr k))
      trichotomous := fun x y l k =>
        Subtype.ext (p.e.injective (congrArg Subtype.val
          (s.trichotomous (f x) (f y) (mt (p.agree _ _ _).mp l) (mt (p.agree _ _ _).mp k))))
    }
  have mi := Readback.minima (arithmetic H) (Declared.induction (arithmetic H) r)
  have ti := p.lift _ _ mi
  apply (Descent.restrict_iff m q.dom q.rel).mp
  intro P e g
  exact ti P e fun x step => g x fun y l => step y ((Declared.within l.1 l.2.1).mpr l.2.2)

theorem one_to_zero (pr : Bare.proves (minus 1) q) : derives (Tagged.T 0) q := by
  apply (level_WO _ _).mpr
  intro B m t
  obtain ⟨G⟩ := Local.ground m t
  rcases dichotomy G.ar with h|⟨a,h⟩
  · exact at_head (Rich.ground G h) (Rich.placed G) m pr
  obtain ⟨_,_,K,_,⟨p⟩⟩ := Weak.boundedPlacement G h
  exact at_head K p m pr

theorem first_program (q : Declared.Order) :
    proven rec₂ Z2 q ↔ Bare.proves (minus 1) q :=
  ⟨Old.first,fun t => (rec_program q).mp (one_to_zero t)⟩

theorem first_primitive (p : Primitive.Presented) :
    proven prim₂ Z2 p ↔ Bare.proves (minus 1) p.declared := first_program _

theorem first_pto : size rec₂ Z2 = pto (minus 1) := by
  apply le_antisymm
  · exact Fragments.upper _ fun q h => otp_le ((first_program q).mp h)
  exact pto_le fun q h => instance_le _ ((first_program q).mpr h)

theorem one_z2 : IBLP.Shift.R (IBLP.WF030.fromLimit 0 [1]) = size rec₂ Z2 :=
  (YNext.address.1.trans (Bare.integer_points (by decide : 0<1)).1.symm).trans first_pto.symm

theorem one_zero : IBLP.Shift.R (IBLP.WF030.fromLimit 0 [1]) = size convention (Tagged.T 0) :=
  one_z2.trans zero_ordinals.1.symm

#print axioms first_program
#print axioms first_primitive
#print axioms first_pto
#print axioms one_z2
#print axioms one_zero
end GapStudy.Joint
