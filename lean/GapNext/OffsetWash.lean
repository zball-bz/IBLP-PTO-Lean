import GapNext.OffsetInduct

/-! The harmless normalization of off-diagonal marker symbols preserves placements and all arithmetic. The restricted model is selected only after normalization. -/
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


theorem tidy (V : ℕ → U → U → Prop) : Clean.rel (Clean.rel V)=Clean.rel V := by
  funext i x y
  by_cases a : i=0
  · subst i;rfl
  unfold Clean.rel
  split_ifs <;> rfl

theorem agree {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
    (P : RankTransfer.Placement H W D) :
    Nonempty (RankTransfer.Placement (Clean.head H) W D) := by
  refine ⟨P.B,P.e,?_,P.map,P.mem,P.nums,P.pair,P.down,P.source⟩
  intro t x y
  rw [Clean.reads]
  exact P.agree _ _ _

def washed (S : Chain V d₀) : Chain (Clean.rel V) d₀ :=
  ⟨Clean.ground S.M,S.R,Outer.numbers S.num,
    (one_instance (Clean.ground S.M) (Outer.numbers S.num)).2.1.mp
      (Outer.open_normal S.head ((one_instance S.M S.num).2.1.mpr S.each))⟩

theorem carried {L : List Formula} (f : Fragment.Local d₀ L)
    (S : Chain V d₀) (u : Exhaust S.head S.R) :
    ∃ C : Port (Clean.rel V), C.head=Clean.head S.head ∧ Tables.Satisfies C.view (Fragment.shared++L) := by
  obtain ⟨C,t,h⟩ := Fragment.restrict f (washed S) (Outer.closed_normal S.head u)
  have q : C.port.head=Clean.head S.head := by
    change C.toChain.head=(washed S).head
    rw [t]
  refine ⟨C.port,q,?_⟩
  change Tables.Satisfies (Clean.rel C.rel) _
  rwa [C.clean (tidy V)]

#print axioms carried
end GapStudy.GapNext.Offset
