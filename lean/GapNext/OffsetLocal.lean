import GapNext.OffsetChoose

/-! Every extra finite theory whose witnesses persist in sufficiently late restrictions yields one uniform reflection instance. -/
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

namespace Fragment
open Tables

theorem ambient (S : Chain V d₀) (u : Exhaust S.head S.R) :
    ∀ p∈segment d₀, Valid V (fun _ => True) p := by
  letI : Nonempty U := ⟨S.M.omega⟩
  rintro p (rfl|h)
  · exact (Syntax.cover_valid S.head S.num).mpr u
  exact (loose_models _).mpr ⟨S.M,(one_instance S.M S.num).2.1.mpr S.each⟩ _ h

theorem local_base (S : Chain V d₀) (u : Exhaust S.head S.R) : Relevant S shared := by
  cases d₀ with
  | zero =>
    letI : Nonempty U := ⟨S.M.omega⟩
    obtain ⟨M,l⟩ := RealGap.segment_layers.mp (ambient S u)
    exact ⟨[],fun C _ _ => background C (.inl (C.collect (Tables.collect M l)))⟩
  | succ n =>
    obtain ⟨b,h⟩ := Narrow.supplied S.M ((one_instance S.M S.num).2.1.mpr S.each)
    exact ⟨[b],fun C _ w => background C
      (.inr ⟨_,C.certificate (w b List.mem_cons_self) h⟩)⟩

def Local (d : ℕ) (L : List Formula) :=
  ∀ {X : Type} {T : ℕ → X → X → Prop} (S : Chain T d), Exhaust S.head S.R → Relevant S L

theorem restrict {L : List Formula} (q : Local d₀ L)
    (S : Chain V d₀) (u : Exhaust S.head S.R) :
    ∃ C : Region V d₀, C.toChain=S ∧ Satisfies C.rel (shared++L) := by
  obtain ⟨l,f⟩ := together (local_base S u) (q S u)
  obtain ⟨C,h,m⟩ := choose S u l
  exact ⟨C,h,f C h m⟩

#print axioms restrict
end Fragment
end GapStudy.GapNext.Offset
