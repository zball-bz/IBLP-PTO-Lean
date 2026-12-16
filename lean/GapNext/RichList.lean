import GapNext.RichRegister

/-! Each position of a bounded old ordinal has a unique numerical name.
A head enumeration supplies a graph. The least preimage is selected by separation
in the model, so no choice or standardness assumption enters the clock. -/
namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
    {A : SetTree.Arithmetic B.pred (Arithmetic.Reals B)} {P Q : X → Prop}

open Reduct Thin Thin.HeadClock
noncomputable section
variable {G : Local.Ground B}

open Windowed
structure Listing (G : Local.Ground B) (b : Limit (H G)) where
  f : Item G
  surj : Graph.Surj (part (V G)) f (NatPlus.wObj (H G)) (obj (H G) b.val)

theorem listing (G : Local.Ground B) (a : SetTree.Build.Relative.Tall G.ar)
    (b : Limit (H G)) : Nonempty (Listing G b) := by
  obtain ⟨f,h⟩ := (ground G a).hc (NatPlus.wObj (H G)) (((H G).nameOmega _).mpr rfl)
    (obj (H G) b.val) ⟨obj (H G) (HeadClock.zero (H G)),b.property.1⟩
  exact ⟨f,h⟩

namespace Listing
variable {b : Limit (H G)} (L : Listing G b)
def First (i : B.N) (x : O (H G)) :=
  Graph.Entry (V G) L.f.val ((copy G).e i).val (digit (H G) x) ∧
    ∀ j, Mem (V G) j ((copy G).e i).val → ¬Graph.Entry (V G) L.f.val j (digit (H G) x)

variable {i j : B.N} {x y : O (H G)}

theorem first_low {i : X → B.N} {x : X → O (H G)} (v : Term Γ.num i)
    (u : BoundedDef.Term (available G Γ) (fun z => digit (H G) (x z))) :
    Simple Γ (fun w => L.First (i w) (x w)) := by
  have t := known_term (visible_num G v)
  exact lower (G:=G) ((BoundedDef.Def.entry (.const L.f.val) t u).and
    (PacketTower.forall_mem t (BoundedDef.Def.entry (.const L.f.val) (.snd _ id) (u.fst id)).neg))

theorem First.unique {L : Listing G b} (h : L.First i x) (k : L.First j x) : i=j := by
  letI := Canonical.numOrder (H G)
  apply (copy G).e.injective
  exact le_antisymm (le_of_not_gt fun m => h.2 _ m k.1) (le_of_not_gt fun m => k.2 _ m h.1)

theorem First.single {L : Listing G b} (h : L.First i x) (k : L.First i y) : x=y := by
  have a := Image.entry_part (H G) L.f (OldInduction.old (H G) ((copy G).e i))
  exact obj_inj (H G) (L.surj.1.single ((a (obj _ x)).mpr h.1) ((a (obj _ y)).mpr k.1))

theorem complete (x : O (H G)) (l : x < b.val) : ∃ i, L.First i x := by
  obtain ⟨v,t⟩ := (L.surj.2 (obj _ x)).mp l
  obtain ⟨n,rfl⟩ := NatPlus.numbers (H G) _ (L.surj.1.domain t)
  let R (i : Reduct.Num (V G)) := Graph.Entry (V G) L.f.val i.val (digit (H G) x)
  have d : BoundedDef.Def (V G) {BoundedDef.nat} R :=
    BoundedDef.Def.entry (.const _) (.inl rfl) (.const _)
  have ne : ∃ i, R i := ⟨n,(Image.entry_part (H G) _ _ _).mp t⟩
  obtain ⟨m,e,k⟩ := choose_min (H G) (BoundedDef.numbers (H G)) d ne
  obtain ⟨i,rfl⟩ := (copy G).e.surjective m
  refine ⟨_,e,?_⟩
  intro j u
  have l := Canonical.omega_sub (H G) _ (((H G).numbers _).mp ((copy G).e i).property) _ u
  exact k ⟨_,((H G).numbers _).mpr l⟩ u

#print axioms first_low
#print axioms complete
end Listing
end
end GapStudy.GapNext.Rich

