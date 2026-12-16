import GapNext.CeilingUniversal

/-! Weak countable recursion and the open two-block gap are strictly below the native 1-Y word (1,4). The separating order is over all naturals and its comparison has no unbounded search. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}


open ThreeSort ThreeSort.Arithmetic
theorem separation :
    ∃ P : Presentation, NoSearch P.index ∧
      proves (plus 2) (Declared.ofFull P) ∧
      ¬derives Weak.W (Declared.ofFull P) ∧
      Fragments.size convention Weak.W < (Declared.ofFull P).otp := by
  obtain ⟨P,c,p,h⟩ := larger_in (A:=Universal.witness) (Γ:=plus 2)
    (fun _ e => .inl e) (fun _ g => plus_pure g) Universal.program_pr auxiliary
  have l := (Universal.bound.trans_lt h).trans_le (Declared.full_le P)
  exact ⟨P,c,p,fun e => l.not_ge (Fragments.instance_le convention e),l⟩

theorem weak_strict : Fragments.size convention Weak.W < seedRank 3 := by
  obtain ⟨P,_,h,_,l⟩ := separation
  exact l.trans (global_strict (by decide : 0<2) h)

theorem open_strict : pto (loose 0) < seedRank 3 :=
  Weak.exact_pto.symm.trans_lt weak_strict

theorem cut_strict : pto RealGap.cut < seedRank 3 :=
  Weak.cut_pto.symm.trans_lt weak_strict

theorem height_strict : pto RealGap.tw < seedRank 3 :=
  Weak.height_pto.symm.trans_lt weak_strict

theorem gap :
    pto (loose 0) < pto (minus 2) ∧ pto (loose 0) < pto (plus 2) := by
  obtain ⟨a,b⟩ := integer_points (by decide : 0<2)
  exact ⟨open_strict.trans_eq a.symm,open_strict.trans_eq b.symm⟩

theorem interval :
    rho Leaf.Twin.Broad.Sixteen.point < Fragments.size convention Weak.W ∧
    Fragments.size convention Weak.W < rho (seedWord 3) :=
  ⟨Leaf.Twin.Broad.Sixteen.weak,weak_strict⟩

#print axioms separation
#print axioms weak_strict
#print axioms open_strict
#print axioms gap
#print axioms interval
end GapStudy.GapNext.Ceiling
