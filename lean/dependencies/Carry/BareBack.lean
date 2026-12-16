/-
Some proof steps adapted from Gap/RankTransfer in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BareIndependence
import OneYTruth.Gap.RankTransfer

/-! Change of background. If the old heads correspond, a particular
WO assertion can be transferred even in the presence of more outer
reals. We use the upstream rank transfer, including on partial domains. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open OneY.PairPTO.Calibration
variable {W : Type} {T : ℕ → W → W → Prop} {K : HeadData T} {Q : Declared.Order}

theorem arithmetic (H : HeadData V) :
    ModelOf paBase (Eliminate.relation H) (Reals V) := by
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨_,g⟩ := named H
  rw [←Eliminate.tests_eq]
  exact g.frame.aca

theorem pull (p : RankTransfer.Placement K (Eliminate.relation H) (Reals V))
    (s : Holds K Q) : Holds H Q := by
  letI : Nonempty (Num V) := ⟨⟨_,(H.numbers _).mpr H.least.1.1.choose_spec.1⟩⟩
  letI : Nonempty (Num T) := ⟨p.e (Classical.arbitrary (Num V))⟩
  let f : {x // Descent.inside (Eliminate.relation H) Q.dom x} →
      {x // Descent.inside (Eliminate.relation K) Q.dom x} :=
    fun x => ⟨p.e x.val,(p.agree_dom _ _).mpr x.property⟩
  refine ⟨?_,?_⟩
  · have m := s.1
    exact {
      irrefl := fun x l => m.irrefl (f x) ((p.agree _ _ _).mpr l)
      trans := fun x y z l k => (p.agree _ _ _).mp
        (m.trans (f x) (f y) (f z) ((p.agree _ _ _).mpr l) ((p.agree _ _ _).mpr k))
      trichotomous := fun x y l k =>
        Subtype.ext (p.e.injective (congrArg Subtype.val
          (m.trichotomous (f x) (f y) (mt (p.agree _ _ _).mp l) (mt (p.agree _ _ _).mp k))))
    }
  have mi := Readback.minima (arithmetic K) (Declared.induction (arithmetic K) s.2)
  have ti := p.lift _ _ mi
  apply (Descent.restrict_iff (arithmetic H) Q.dom Q.rel).mp
  intro P h g
  exact ti P h fun x step => g x fun y e => step y ((Declared.within e.1 e.2.1).mpr e.2.2)

namespace Chain
variable {n : ℕ} (S : Chain V n)

def nums : Num V ≃ Num S.rel where
  toFun x := ⟨⟨x.val,S.old (S.head.num_old x)⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem reads (t : ℕ) (x y : Num V) :
    Eliminate.relation S.core t (S.nums x) (S.nums y) ↔ Eliminate.relation S.head t x y := by
  let σ : ℕ → Old V := fun i =>
    if i=0 then NatPlus.wObj S.head else if i=1 then OldInduction.old S.head x else
      OldInduction.old S.head y
  have e := HeadClock.equivalent ((BareRun.formula t).small 0 1 2) S.oldIso S.preserves σ
  rw [EdgeCode.Sat,(BareRun.formula t).read,EdgeCode.Sat,(BareRun.formula t).read] at e
  exact e.symm

noncomputable def placement :
    RankTransfer.Placement S.core (Eliminate.relation S.head) (Reals V) where
  B := HeadBackground.outer S.head (Equiv.refl _)
  e := S.nums
  agree := S.reads
  map := fun x => x.val.val
  mem _ _ := Iff.rfl
  nums _ := rfl
  pair x y z h := (HeadBackground.base S.head).pair_eq
    ((S.passage.pair z.val x.val y.val).mp ((Image.pair_part S.core _ _ _).mp h))
  down x y h :=
    ⟨S.oldIso ⟨x,S.head.closed y.property h⟩,rfl⟩
  source _ h := HeadBackground.represents S.head (Equiv.refl _) h

theorem back (h : Holds S.core Q) : Holds S.head Q := pull S.placement h

end Chain
#print axioms pull
#print axioms Chain.back
end OmegaY.PTO.Gap.Thin.Bare.Reglue
