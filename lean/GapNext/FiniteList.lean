import GapNext.FiniteCollectSyntax

/-! The two-block height theory has a finite basis without changing its language. The primitive assignment operations replace the two separation schemes and the replacement scheme. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Tables
def root : List Formula := [extensional,emptyAx,pairAx,unionAx,infinityAx,regAx]
def markers : List Formula :=
  [nameAx 3,nameAx 5,nameAx 7,oldAx,headTrans,omegaAx,numbers,sameOmega,heightAx]
def other : List Formula :=
  [inside choiceAx,inside hcAx,inside (constructible Truth.checks),noEnumAx]
def finiteBase : List Formula :=
  root ++ root.map inside ++ markers ++ other ++ [RealGap.cutAx,Syntax.finiteAx,Syntax.collectAx]

variable {φ : Formula} {small : Bool}

theorem root_basic (p : φ ∈ root) : Basic small φ := by
  simp only [root,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .ext
  · exact .empty
  · exact .pair
  · exact .union
  · exact .infinity
  exact .reg

theorem marked (p : φ ∈ markers) : Boundary φ := by
  simp only [markers,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .A
  · exact .a
  · exact .omega
  · exact .dom
  · exact .trans
  · exact .isOmega
  · exact .num
  · exact .shared
  exact .height

theorem others (p : φ ∈ other) : Base φ := by
  simp only [other,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl|rfl|rfl
  · exact .choice
  · exact .hc
  · exact .vl
  exact .noEnum

theorem split (p : φ ∈ finiteBase) :
    Base φ ∨ φ=RealGap.cutAx ∨ φ=Syntax.finiteAx ∨ φ=Syntax.collectAx := by
  simp only [finiteBase,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with (((a|⟨ψ,a,rfl⟩)|a)|a)|a
  · exact .inl (.outerBase (.basic (root_basic a)))
  · exact .inl (.outerBase (.head (.basic (root_basic a))))
  · exact .inl (.outerBase (marked a))
  · exact .inl (others a)
  exact .inr a

theorem pure (p : φ ∈ finiteBase) : φ.firstOrder := by
  rcases split p with h|rfl|rfl|rfl
  · exact h.first
  · exact RealGap.first_cut
  · exact Syntax.algebra_first
  exact Syntax.first_collect

def Satisfies (V : ℕ → U → U → Prop) (l : List Formula) :=
  ∀ φ ∈ l, Valid V (fun _ => True) φ

theorem of_cut [Nonempty U] (e : ∀ φ ∈ RealGap.cut, Valid V (fun _ => True) φ) :
    Satisfies V finiteBase := by
  obtain ⟨M,L⟩ := RealGap.models_cut.mp e
  intro p h
  rcases split h with a|rfl|rfl|rfl
  · exact e p (.inl a)
  · exact e _ (.inr rfl)
  · exact fun _ _ _ => Syntax.finite_real.mpr (algebra M L)
  exact fun _ _ _ => Syntax.collect_real.mpr (collect M L)

#print axioms of_cut
end Tables
end GapStudy.GapNext.Ceiling
