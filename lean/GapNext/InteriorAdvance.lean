import GapNext.InteriorList

/-! Alternate adding a strict reflection witness with scheduling a declared program pair. The external enumeration uses choice and carries no effectiveness assertion. -/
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

namespace Flight

namespace Stage
noncomputable section
open Classical
variable (L : Stage d₀)

def program := L.separation.choose

def code (Q : Declared.Order) := Encodable.encode (Q.dom,Q.rel)
def entry (d i : ℕ) (Q : Declared.Order) := code Q=i ∧ proves (loose d) Q

def add (Q : Declared.Order) (h : proves (loose d₀) Q) : Stage d₀ where
  orders := Q::L.orders
  valid := by
    intro R e
    rcases List.mem_cons.mp e with rfl|m
    · exact h
    exact L.valid _ m

def grow : Stage d₀ := L.add (Declared.ofFull L.program) L.separation.choose_spec.2.1

def step (i : ℕ) : Stage d₀ :=
  if m : ∃ Q, entry d₀ i Q then L.grow.add m.choose m.choose_spec.2 else L.grow

theorem more (i : ℕ) : L.grow.orders ⊆ (L.step i).orders := by
  unfold step
  split
  · exact fun _ h => List.mem_cons_of_mem _ h
  exact fun _ h => h

theorem extends_orders (i : ℕ) : L.orders ⊆ (L.step i).orders :=
  fun _ m => L.more i (List.mem_cons_of_mem _ m)

theorem strict (i : ℕ) : L.rank < (L.step i).rank := by
  have e : Declared.ofFull L.program ∈ (L.step i).orders := L.more i List.mem_cons_self
  have t := (L.step i).above e
  exact L.separation.choose_spec.2.2.2.trans_le (otp_le t)

theorem extends_language (i : ℕ) : L.language ⊆ (L.step i).language := by
  rintro p (h|v)
  · exact .inl h
  rcases List.mem_cons.mp v with rfl|v
  · exact .inr List.mem_cons_self
  obtain ⟨Q,h,rfl⟩ := List.mem_map.mp v
  exact .inr (List.mem_cons_of_mem _ (List.mem_map_of_mem (L.extends_orders i h)))

theorem include_code (Q : Declared.Order) (p : proves (loose d₀) Q) :
    proves (L.step (code Q)).language Q := by
  have m : ∃ R, entry d₀ (code Q) R := ⟨Q,rfl,p⟩
  have a : m.choose∈(L.step (code Q)).orders := by
    rw [step,dif_pos m]
    exact List.mem_cons_self
  have e := Encodable.encode_injective (show Encodable.encode (m.choose.dom,m.choose.rel)=
    Encodable.encode (Q.dom,Q.rel) from m.choose_spec.1)
  have h := (L.step _).above a
  have q : Original.wo m.choose=Original.wo Q := by
    unfold Original.wo
    rw [show m.choose.dom=Q.dom from congrArg Prod.fst e,
      show m.choose.rel=Q.rel from congrArg Prod.snd e]
  unfold proves at *
  rw [←q]
  exact h

#print axioms include_code
end
end Stage
end Flight
end GapStudy.GapNext.Offset
