import GapNext.OffsetInduction

/-! A single new entry preserves all previous clauses. This yields finite runs of arbitrary internal length even when the natural numbers are externally nonstandard. -/
namespace GapStudy.GapNext.Offset
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling Iterate
variable {d₀ : ℕ} {S : Chain V d₀}

namespace Port
variable (C : Port V)


open Checker

variable (R : Raw C.outside) (S : Schema)
theorem empty : ∃ f, C.Segment R S f R.zero := by
  obtain ⟨f,_,p⟩ := C.core.least.1.1
  refine ⟨f,?_,?_⟩
  · rintro i y ⟨z,v,_⟩
    exact (p _ v).elim
  intro i h
  exact ((C.arithmetic R).zero _ h).elim

theorem more (i : Num V) (f : C.Obj) (q : C.Segment R S f i) :
    ∃ g, C.Segment R S g (R.S i) := by
  have A := C.arithmetic R
  obtain ⟨y,h⟩ := choice A S C.view C.digits (C.lookup f) i
  obtain ⟨g,t⟩ := C.add f i y
  have prev (j : Num V) (l : C.outside lessIndex j i) : C.lookup f j=C.lookup g j := by
    apply C.agree
    intro v
    rw [t,or_iff_left]
    rintro ⟨rfl,_⟩
    exact A.ord.irrefl _ l
  have new : C.lookup g i=y := by
    apply C.found
    refine ⟨(t _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
    intro v b
    exact ((t _ _).mp b |>.resolve_left (fun k => A.ord.irrefl _ (q.1 _ _ k))).2
  refine ⟨g,?_,?_⟩
  · intro j v m
    apply (C.successor_case _ _ _).mpr
    exact ((t _ _).mp m).imp (q.1 _ _) And.left
  intro j l
  rcases (C.successor_case _ _ _).mp l with e|rfl
  · rw [←prev j e]
    exact need_agree A (q.2 j e) (fun k v => prev _ (A.ord.trans _ _ _ v e))
  rw [new]
  exact need_agree A h prev

theorem arbitrarily_long (n : Num V) : ∃ f, C.Segment R S f n := by
  apply C.induction R (C.available R S) (C.empty R S) _ n
  rintro i ⟨f,e⟩
  exact C.more R S i f e

#print axioms arbitrarily_long
end Port
end GapStudy.GapNext.Offset
