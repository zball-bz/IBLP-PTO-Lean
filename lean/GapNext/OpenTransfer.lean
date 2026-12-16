/-
Proof of OpenPlacement.back adapted from Carry/BareBack and
OneYTruth/Gap/RankTransfer, Phyrion1343/WO-PTO-Lean
b4dc2463930f30eea58652e6055ad94e9380e1be. Apache-2.0,
see ../LICENSE-WO-PTO-Lean. Changed the target to an arbitrary
three-sorted Henkin structure.
-/
import GapNext.FamilyFrame
import GapNext.WeakUpper

/-! Placement transfers the linear order laws as well as the induction on
its declared domain. The bounded branch of the internal L dichotomy uses no recursion. -/
namespace GapStudy.GapNext.Weak
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

open OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open SetTree.Build.Relative

def OpenPlacement (M : ThreeSort.Model) : Prop :=
  ∃ (U : Type) (V : ℕ → U → U → Prop) (K : Bare.Ground V),
    NoBound K.toHeadData 2 ∧ Nonempty (RankTransfer.Placement K.toHeadData M.pred
      (Arithmetic.Reals M))

theorem OpenPlacement.back (h : OpenPlacement M) (m : Numeric M)
    {Q : Declared.Order} (pr : Bare.proves (loose 0) Q) : WO M Q := by
  obtain ⟨U,V,K,b,⟨p⟩⟩ := h
  let H := K.toHeadData
  letI := M.num
  letI : Nonempty (Num V) := ⟨p.e (Classical.arbitrary M.N)⟩
  obtain ⟨s,r⟩ := (loose_iff_holds 0 Q).mp pr K b
  let f : {x // Descent.inside M.pred Q.dom x} →
      {x // Descent.inside (Eliminate.relation H) Q.dom x} :=
    fun x => ⟨p.e x.val,(p.agree_dom _ _).mpr x.property⟩
  refine ⟨?_,(min_iff m Q).mpr ?_⟩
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
  apply (Descent.restrict_iff m Q.dom Q.rel).mp
  intro P e g
  exact ti P e fun x step => g x fun y l => step y ((Declared.within l.1 l.2.1).mpr l.2.2)

theorem open_of_placed (h : Bare.Placed 2 M.pred (Arithmetic.Reals M)) : OpenPlacement M := by
  obtain ⟨U,V,K,g,p⟩ := h
  obtain ⟨_,l⟩ := g.localSupply
  refine ⟨U,V,K,?_,p⟩
  intro j e q m
  obtain ⟨t,w,d,c,r,a,_⟩ := l j e q m
  exact ⟨t,w,d,c,r,a⟩

theorem boundedPlacement (B : Local.Ground M) {a : SetTree.Obj B.ar} (h : First a) :
    OpenPlacement M := by
  letI := M.num
  letI := M.real
  exact open_of_placed (Shell.bounded_case (Finite.plain (M:=M) (n:=0) Fin.elim0 B)
    (D:=B.ar) h (by decide))

#print axioms OpenPlacement.back
#print axioms boundedPlacement
end GapStudy.GapNext.Weak

