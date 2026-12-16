import GapNext.OffsetGround

/-! Two adjacent stages bound the product. The old-number comparison adapts Carry/BareBack and WO-PTO-Lean b4dc246, Apache-2.0. -/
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

theorem products : GapStudy.Window.Products C.rel := by
  apply GapStudy.Window.products C.core
  intro a b
  obtain ⟨d,h,u,v⟩ := C.together a b
  obtain ⟨e,k,t⟩ := h.step
  obtain ⟨g,l,w⟩ := k.step
  refine ⟨⟨g,l.at_top⟩,?_⟩
  intro x y hx hy
  obtain ⟨z,m,q⟩ := t.pair w (h.trans _ u _ hx) (h.trans _ v _ hy)
  exact ⟨⟨z,C.trans _ l.at_top _ m⟩,m,(C.passage.pair _ _ _).mpr q⟩

theorem envelope (x y : C.Obj) : ∃ b, Head.Trans C.rel b ∧ Mem C.rel x b ∧ Mem C.rel y b := by
  obtain ⟨d,h,u,v⟩ := C.together x y
  exact ⟨⟨d,h.at_top⟩,fun a p b l => h.trans a.val p b.val l,u,v⟩

def nums : Num V ≃ Num C.rel where
  toFun x := ⟨⟨x.val,C.old (C.head.num_old x)⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem reads (t : ℕ) (x y : Num V) :
    Eliminate.relation C.core t (C.nums x) (C.nums y) ↔ Eliminate.relation C.head t x y := by
  let σ : ℕ → Old V := fun i =>
    if i=0 then NatPlus.wObj C.head else if i=1 then OldInduction.old C.head x else
      OldInduction.old C.head y
  have e := HeadClock.equivalent ((BareRun.formula t).small 0 1 2) C.oldIso C.preserves σ
  rw [EdgeCode.Sat,(BareRun.formula t).read,EdgeCode.Sat,(BareRun.formula t).read] at e
  exact e.symm

noncomputable def placement :
    RankTransfer.Placement C.core (Eliminate.relation C.head) (Reals V) where
  B := HeadBackground.outer C.head (Equiv.refl _)
  e := C.nums
  agree := C.reads
  map := fun x => x.val.val
  mem _ _ := Iff.rfl
  nums _ := rfl
  pair x y z h := (HeadBackground.base C.head).pair_eq
    ((C.passage.pair z.val x.val y.val).mp ((Image.pair_part C.core _ _ _).mp h))
  down x y h :=
    ⟨C.oldIso ⟨x,C.head.closed y.property h⟩,rfl⟩
  source _ h := HeadBackground.represents C.head (Equiv.refl _) h

theorem back {Q : Declared.Order} (h : Holds C.core Q) : Holds C.head Q := pull C.placement h


#print axioms products
#print axioms placement
end Region
end GapStudy.GapNext.Offset
