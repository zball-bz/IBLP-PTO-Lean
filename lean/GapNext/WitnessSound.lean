import GapNext.WitnessOrdinary

/-! Use two placements in succession, first from the terminal union and then to the standard numbers. No assumption that the accepted codes are total comparisons is needed. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Standard
open ThreeSort.Arithmetic

theorem lift {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
    (P : RankTransfer.Placement H W D) {d : Option ℕ} {r : ℕ}
    (w : Descent.OnDomain (Eliminate.relation H) (Reals V) d r) :
    Induct D (Descent.restrict W d r) := by
  letI : Nonempty (Num V) := ⟨⟨_,(H.numbers _).mpr H.least.1.1.choose_spec.1⟩⟩
  have m := Bare.Reglue.arithmetic H
  have a := P.lift d r (Readback.minima m (Declared.induction m w))
  intro X h f
  exact a X h fun i ih => f i fun j l => ih j ((Declared.within l.1 l.2.1).mpr l.2.2)

theorem induction (e : ℕ) (p : standard Checker.index e e) :
    Induct (ThreeSort.Arithmetic.Reals ordinary)
      (Descent.restrict standard (some e.unpair.1) e.unpair.2) := by
  obtain ⟨B⟩ := Weak.standard_ground
  obtain ⟨U,V,K,s,⟨P⟩⟩ := Rich.all_placements (Weak.standard_weak B)
  let H := K.toHeadData
  letI : Nonempty (Num V) := ⟨P.e 0⟩
  obtain ⟨r,t,_⟩ := Check.in_omega H 1
  let S : Chain V 0 := ⟨K,r,t,(one_instance K (n:=0) t).2.1.mp s⟩
  have f := restricted S (P.e.trans S.nums)
    (fun i x y => (S.reads _ _ _).trans (P.agree i x y)) e p
  exact lift P ((Descent.restrict_iff (Bare.Reglue.arithmetic H) _ _).mp (lift S.placement f))

theorem decode (e x y : ℕ) :
    Numeric.Edge Raw.standardModel e x y ↔ Descent.restrict standard (some e.unpair.1) e.unpair.2 x y := by
  have eq (i x y : ℕ) : Numeric.read Raw.standardModel i x y ↔ standard i x y := by
    rw [Numeric.read,Numeric.reference]
    exact (Nat.Partrec.Code.evaln_complete :
      1 ∈ (Denumerable.ofNat Nat.Partrec.Code i).eval (Nat.pair x y) ↔ _)
  simp only [Numeric.Edge,eq,Descent.restrict,Descent.inside]
  rfl

theorem wf (e : ℕ) (p : standard Checker.index e e) :
    WellFounded (Numeric.Edge Raw.standardModel e) := by
  let r := Numeric.Edge Raw.standardModel e
  have a := induction e p (Acc r) (all_reals _)
    (fun x ih => .intro x (fun y l => ih y ((decode _ _ _).mp l)))
  exact ⟨a⟩

#print axioms wf
end Standard
end GapStudy.GapNext.Ceiling
