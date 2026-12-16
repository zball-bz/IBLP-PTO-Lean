import GapNext.OffsetWash

/-! Exhausted open cuts inherit a standard placement from the global solution. A local fragment therefore passes the ordinary soundness test independently of its provability spectrum. -/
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


open ThreeSort.Arithmetic (ordinary all_reals)

def Stands (H : HeadData V) :=
  Nonempty (RankTransfer.Placement H standard (ThreeSort.Arithmetic.Reals ordinary))

theorem inside {S : Chain V d₀} (P : Stands S.head) : Stands S.core := by
  obtain ⟨P⟩ := P
  refine ⟨P.B,P.e.trans S.nums,?_,fun x => P.map (S.oldIso.symm x),?_,?_,?_,?_,P.source⟩
  · intro t x y
    exact (S.reads _ _ _).trans (P.agree _ _ _)
  · intro x y
    exact P.mem _ _
  · exact P.nums
  · intro x y z h
    apply P.pair
    apply (Image.pair_part S.head _ _ _).mpr
    exact (S.passage.pair z.val x.val y.val).mp ((Image.pair_part S.core _ _ _).mp h)
  intro z y h
  obtain ⟨x,e⟩ := P.down z (S.oldIso.symm y) h
  exact ⟨S.oldIso x,e⟩

theorem anchored (d : ℕ) : ∃ (U : Type) (V : ℕ → U → U → Prop) (S : Chain V d),
    Exhaust S.head S.R ∧ Stands S.head := by
  obtain ⟨U,V,M,h,⟨P⟩⟩ := Ordinary.placed d
  obtain ⟨C,l⟩ := set_cut_at M h
  subst M
  have u : NoBound C.core (d+2) :=
    (Syntax.open_valid C.ground _).mp (C.counter.1 _ (.inr rfl))
  exact ⟨C.Obj,C.rel,⟨C.ground,C.idx,C.index,(one_instance C.ground C.index).2.1.mp u⟩,
    C.exhaust,inside (S:=C.toChain) ⟨P⟩⟩

theorem accepts {L : List Formula} (pur : ∀ p∈L, p.firstOrder) (f : Fragment.Local d₀ L) :
    Reliable (Fragment.spec L pur) := by
  obtain ⟨U,V,S,l,⟨P⟩⟩ := anchored d₀
  obtain ⟨C,m,u⟩ := carried f S l
  obtain ⟨p⟩ := agree P
  rw [←m] at p
  intro e q
  have t := Port.pull (C:=C) (Fragment.spec L pur) p u e q
  let r := Numeric.Edge Raw.standardModel e
  have a := t (Acc r) (all_reals _)
    (fun x ih => .intro x (fun y b => ih y ((Standard.decode _ _ _).mp b)))
  exact ⟨a⟩

#print axioms accepts
end GapStudy.GapNext.Offset
