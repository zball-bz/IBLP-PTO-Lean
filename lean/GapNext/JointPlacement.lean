/-
Arithmetic transport adapted from OneYTruth/Gap/EarlyPlacement and
OneYTruth/BareGap/Keep, Phyrion1343/WO-PTO-Lean
b4dc2463930f30eea58652e6055ad94e9380e1be. Apache-2.0,
see ../LICENSE-WO-PTO-Lean. Adapted to the directed union.
-/
import GapNext.JointHeight

/-! Rank placement and arithmetic tests move through the common old carrier.
This applies to arbitrary number domains, with no truth condition on arithmetic. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
open Bare Bare.Reglue
variable {K : Ground V}
namespace Diagram
variable (F : Diagram K) {b c d : Limit K.toHeadData}
noncomputable section

variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

def nums (b : Limit K.toHeadData) : Num (F b).P ≃ Num F.rel :=
  Equiv.ofBijective (fun i => ⟨F.put b i.val,(F.head.numbers _).mpr (by
    change F.E _ F.omega
    rw [←F.om b]
    exact (F.mem b _ _).mp (((F b).M.head.numbers _).mp i.property))⟩) (by
    constructor
    · intro x y e
      exact Subtype.ext (F.inject b (congrArg Subtype.val e))
    rintro ⟨x,h⟩
    change F.E x F.omega at h
    rw [←F.om b] at h
    obtain ⟨y,m,rfl⟩ := (F.members b _ _).mp h
    exact ⟨⟨_,((F b).M.head.numbers _).mpr m⟩,rfl⟩)

theorem old_omega (b : Limit K.toHeadData) :
    F.old b (NatPlus.wObj (F b).M.head) = NatPlus.wObj F.head := Subtype.ext (F.om b)

theorem read (b : Limit K.toHeadData) (t : ℕ) (x y : Num (F b).P) :
    Eliminate.relation (F b).M.head t x y ↔ Eliminate.relation F.head t (F.nums b x) (F.nums b y) := by
  let G := (F b).M.head
  let σ := fun i : ℕ => if i=0 then NatPlus.wObj G else if i=1 then OldInduction.old G x
    else OldInduction.old G y
  have q := equivalent ((BareRun.formula t).small 0 1 2) (F.old b) (F.faithfulOld b) σ
  rw [EdgeCode.Sat,EdgeCode.Sat,(BareRun.formula t).read,(BareRun.formula t).read] at q
  simp (disch:=decide) only [σ,G,comp_apply,if_true,F.old_omega] at q
  exact q

theorem pair_old (b : Limit K.toHeadData) (x y z : Old (F b).P) :
    Graph.Pair (part (F b).P) z x y ↔
    Graph.Pair (part F.rel) (F.old b z) (F.old b x) (F.old b y) := by
  let σ := fun i : ℕ => if i=0 then z else if i=1 then x else y
  have t := equivalent (Val.pair_matrix 0 1 2) (F.old b) (F.faithfulOld b) σ
  rw [EdgeCode.Sat,EdgeCode.Sat,Graph.pair_real,Graph.pair_real] at t
  exact t

def transfer (b : Limit K.toHeadData)
    (L : RankTransfer.Placement (F b).M.head W D) : RankTransfer.Placement F.head W D where
  B := L.B
  e := L.e.trans (F.nums b)
  agree t x y := (F.read b t (L.e x) (L.e y)).symm.trans (L.agree t x y)
  map := L.map ∘ (F.old b).symm
  mem x y := by simp only [comp_apply,L.mem,F.faithfulOld,(F.old b).apply_symm_apply]
  nums x := by
    have e : OldInduction.old F.head (F.nums b (L.e x)) =
        F.old b (OldInduction.old (F b).M.head (L.e x)) := rfl
    simp only [comp_apply,Equiv.trans_apply,e,(F.old b).symm_apply_apply,L.nums]
  pair x y z h := L.pair _ _ _ ((F.pair_old b _ _ _).mpr (by
    simp only [(F.old b).apply_symm_apply]; exact h))
  down z y l := by
    obtain ⟨x,h⟩ := L.down z ((F.old b).symm y) l
    exact ⟨F.old b x,by simp [h]⟩
  source := L.source

def placed (L : RankTransfer.Placement K.toHeadData W D) :
    RankTransfer.Placement F.ground.toHeadData W D :=
  F.transfer (start K) ((F (start K)).copy.placed L)

#print axioms placed
end
end Diagram
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

