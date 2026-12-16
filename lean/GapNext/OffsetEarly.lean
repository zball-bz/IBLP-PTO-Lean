import GapNext.OffsetRegion

/-! Every member of the limit carrier is already in a stage with strictly smaller offset. -/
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

namespace Region
variable (C : Region V d₀)

theorem late : Mem V C.M.height C.clock := by
  obtain ⟨t,b,u⟩ := C.toChain.stage (omega_below C.head)
  have lt := (Chain.Stage.compare u C.chart C.infinite).1
  exact (Chain.Stage.least u).elim
    (fun h => (Chain.Stage.ord C.chart).1 _ lt _ h) (fun e => e.symm ▸ lt)

theorem head_in : Mem V C.M.carrier C.carrier ∧ Mem V C.M.height C.carrier := by
  have h := C.late
  have k := (Chain.Stage.trace C.chart _).mp h
  refine ⟨?_,k.1⟩
  obtain ⟨_,E,r⟩ := C.chart
  rw [←r,E.end_eq,←E.head]
  exact E.contains (.inr rfl) h (.inr rfl)

theorem open_top : Endpoint.Limit V C.clock := by
  intro x l
  obtain ⟨q,j,a,m,e,h⟩ := C.before l
  exact ⟨_,h,(Chain.Stage.compare e C.chart m).1⟩

def Early (a : U) := ∃ q c, Mem V q C.atOrd ∧ C.toChain.Stage q c a

theorem member (x : C.Obj) : ∃ a, C.Early a ∧ Mem V x.val a := by
  obtain ⟨_,E,r⟩ := C.chart
  obtain ⟨_,_,p⟩ := E.F.rows C.clock (.inr rfl)
  obtain ⟨_,_,_,_,lim,_⟩ := E.F.run.2.2.2.1 _ _ _ _ p
  have k := lim ⟨fun f => f _ C.late,
    Endpoint.Limit.no C.head (Chain.Stage.ord C.chart) C.open_top⟩
  have l : Mem V x.val (E.L C.clock) := by rw [←E.end_eq,r];exact x.property
  obtain ⟨j,m,y,t,v,h,u⟩ := (k _).mp l
  obtain ⟨q,i,a,f,g,w⟩ := C.before m
  use a,⟨q,i,f,g⟩
  have lt := (Chain.Stage.compare g C.chart f).1
  obtain ⟨_,D,rfl⟩ := g
  rw [E.overlap D lt]
  rw [E.F.unique h] at u
  exact E.F.nested C.head _ _ w (.inl lt) _ u

namespace Early
variable {C : Region V d₀} (a' : C.Early a)
include a'

theorem stage : C.toChain.Level a := by
  obtain ⟨i,j,_,h⟩ := a'
  exact ⟨i,j,h⟩

theorem trans : Head.Trans V a := a'.stage.trans

theorem at_top : Mem V a C.carrier := by
  obtain ⟨i,j,p,h⟩ := a'
  exact (Chain.Stage.compare h C.chart p).2

end Early
#print axioms member
end Region
end GapStudy.GapNext.Offset
