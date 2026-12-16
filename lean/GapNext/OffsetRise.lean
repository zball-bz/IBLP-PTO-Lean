import GapNext.OffsetEarly

/-! Taking a successor below the chosen limit suffices for every bounded definability step. -/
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

theorem grow (l : Mem V q C.atOrd) : ∃ i, Mem V i C.atOrd ∧ Check.Succ V q i := by
  have o := PairLex.member_ord C.head.height_ord C.chart.1.right
  obtain ⟨i,a,b⟩ := PacketTower.succ C.head o l
  rcases a with s|rfl
  · refine ⟨_,s,fun z => ⟨fun h => b.2 _ h,?_⟩⟩
    rintro (u|rfl)
    · exact (PairLex.member_ord o s).1 _ b.1 _ u
    exact b.1
  exact (Endpoint.Limit.no C.head o C.limit ⟨_,b⟩).elim

open Parse Truth
namespace Early
variable {C : Region V d₀} (e₀ : C.Early d)
include e₀

theorem next : ∃ a, C.Early a ∧ ∃ v t, Truth.RowTest V d v t ∧ Levels.Def V (Truth.tests V) a d v t := by
  obtain ⟨q,c,x,h⟩ := e₀
  obtain ⟨i,m,e⟩ := C.grow x
  obtain ⟨j,a,v⟩ := C.toChain.stage (C.head.height_ord.1 _ C.chart.1.right _ m)
  have step := Chain.Stage.succ h v e
  refine ⟨a,⟨i,j,m,v⟩,?_⟩
  obtain ⟨_,D,rfl⟩ := h
  obtain ⟨_,E,rfl⟩ := v
  rw [E.overlap D step.1,E.end_eq]
  obtain ⟨r,s,t⟩ := E.F.rows _ (.inl step.1)
  have test := (E.F.run.2.2.2.1 _ _ _ _ t).2.2.1
  exact ⟨r,s,test,(E.equation (.inr rfl)).defn _ step _ _ test⟩

theorem step : ∃ a, C.Early a ∧ Step V d a := by
  obtain ⟨a,h,u,v,e,m⟩ := e₀.next
  exact ⟨a,h,Step.of_def C.head e₀.trans e m⟩

theorem define {φ : Formula} (m : Matrix false φ) (σ : ℕ → Inside V d) :
    ∃ g, Mem V g C.carrier ∧ ∀ z, Mem V z g ↔
      ∃ x : Inside V d, x.val=z ∧ EdgeCode.Sat (inner V d) φ (update σ 0 x) := by
  obtain ⟨a,h,u,v,e,p⟩ := e₀.next
  obtain ⟨g,b,q⟩ := define_all C.head e p m σ
  exact ⟨g,C.trans _ h.at_top _ b,q⟩

theorem both (v : C.Early a) :
    ∃ b, C.Early b ∧ PacketTower.Below V d b ∧ PacketTower.Below V a b := by
  rcases e₀.stage.inclusion v.stage with u|u
  · exact ⟨a,v,u,fun _ x => x⟩
  exact ⟨d,e₀,fun _ x => x,u⟩

end Early
#print axioms grow
end Region
end GapStudy.GapNext.Offset
