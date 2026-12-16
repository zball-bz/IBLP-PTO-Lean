import GapNext.OffsetPairs

/-! The old subset and graph-image conditions pass down to every restriction. A two-block certificate also passes down if its carrier is in the restriction. -/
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

open Tables

theorem collect (h : Collect V) : Collect C.rel := by
  constructor
  · intro b e a m x q
    exact h.subset b.val e a.val m x.val (fun z v => q ⟨z,C.down x z v⟩ v)
  intro b e a m f t
  have g : Tables.Total V a.val b.val f.val := by
    intro z k
    let z' : C.Obj := ⟨z,C.down a z k⟩
    obtain ⟨y,r,u⟩ := t z' k
    refine ⟨y.val,r,fun w p => ?_⟩
    let w' : C.Obj := ⟨w,C.down b w p⟩
    exact (C.passage.entry f z' w').symm.trans ((u w' p).trans Subtype.ext_iff)
  obtain ⟨d,u,l⟩ := h.image b.val e a.val m f.val g
  refine ⟨⟨d,C.down b _ u⟩,u,fun y => (l y.val).trans (and_congr Iff.rfl ?_)⟩
  constructor
  · rintro ⟨x,k,s⟩
    exact ⟨⟨x,C.down a _ k⟩,k,(C.passage.entry f _ _).mpr s⟩
  rintro ⟨x,k,s⟩
  exact ⟨x.val,k,(C.passage.entry f x y).mp s⟩

def restrict (l : Mem V b C.carrier) :
    Narrow.carrier C.rel ⟨b,l⟩ ≃ Narrow.carrier V b where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,C.trans _ l _ x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem certificate (l : Mem V b C.carrier) (v : Narrow.Certificate V b) :
    Narrow.Certificate C.rel ⟨b,l⟩ := by
  refine ⟨fun x m => v.old x.val m,?_⟩
  intro p e σ η _
  exact (Narrow.stable (V:=Narrow.thin C.rel ⟨b,l⟩) (W:=Narrow.thin V b)
    (σ:=σ) (η:=η) (ξ:=fun _ _ => False) (Tables.pure e) (C.restrict l)
    (fun _ _ _ => Iff.rfl)).mpr (v.small _ e _ _ (fun _ => trivial))

#print axioms certificate
end Region
end GapStudy.GapNext.Offset
