import YNext.ReadFin
import Tiers.Position

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}

class Dimension {n : ℕ} (B : Case n) where
  extra : ℕ

abbrev dim (B : Case n) [Dimension B] := Dimension.extra B+1
abbrev Key (B : Case n) [Dimension B] := Lex (Fin (dim B)→Ord B)
abbrev Price (B : Case n) [Dimension B] (m : ℕ) := Lex (Fin m × Key B)
variable [Dimension B]

structure Moment (B : Case n) [Dimension B] (m : ℕ) where
  owner : Ord B
  band : Fin m
  digit : Key B
  slot : Fin 3

abbrev high (B : Case n) [Dimension B] : Key B := toLex (fun _ => brim B)

def Allows (b : Ord B) (p : Key B) : Prop :=
  Monotone (ofLex p) ∧ ∀ i, ofLex p i<b ∨ ofLex p i=brim B

theorem Allows.mono {b c : Ord B} {p : Key B} (v : Allows b p) (l : b≤ c) :
    Allows c p := ⟨v.1,fun i => (v.2 i).imp_left (fun t => t.trans_le l)⟩

theorem Allows.high_at (b : Ord B) : Allows b (high B) :=
  ⟨fun _ _ _ => le_rfl,fun _ => .inr rfl⟩

namespace Moment
variable {a b c : Moment B m}

def fee (a : Moment B m) : Price B m := toLex (a.band,a.digit)

def index (a : Moment B m) : RowRec.Index B.H (dim B) m :=
  ⟨a.owner,a.band,ofLex a.digit⟩

def address (a : Moment B m) : Lex (Ord B × Lex (Price B m × Fin 3)) :=
  toLex (a.owner,toLex (a.fee,a.slot))

theorem equal (p : a.owner=b.owner) (l : a.band=b.band) (d : a.digit=b.digit)
    (w : a.slot=b.slot) : a=b := by cases a;cases b;congr

theorem same_fee : a.fee=b.fee ↔ a.band=b.band ∧ a.digit=b.digit := by simp [fee]

theorem fee_lt : a.fee<b.fee ↔
    a.band<b.band ∨ a.band=b.band ∧ a.digit<b.digit :=
  Prod.Lex.lt_iff

theorem address_injective : Injective (address (m:=m) (B:=B)) := by
  intro a b p
  have e : a.owner=b.owner ∧ a.fee=b.fee ∧ a.slot=b.slot := by simpa [address] using p
  exact equal e.1 (same_fee.mp e.2.1).1 (same_fee.mp e.2.1).2 e.2.2

instance : LinearOrder (Moment B m) := LinearOrder.lift' address address_injective

theorem lt_fee (a b : Moment B m) : a<b ↔
    a.owner<b.owner ∨ a.owner=b.owner ∧
    (a.fee<b.fee ∨ a.fee=b.fee ∧ a.slot<b.slot) := by
  change address a<address b ↔ _
  rw [address,address,Prod.Lex.lt_iff,Prod.Lex.lt_iff]
  rfl

theorem compare (a b : Moment B m) : a<b ↔
    a.owner<b.owner ∨ a.owner=b.owner ∧
    (a.band<b.band ∨ a.band=b.band ∧
      (a.digit<b.digit ∨ a.digit=b.digit ∧ a.slot<b.slot)) := by
  rw [lt_fee,fee_lt,same_fee]
  tauto

theorem owner_le (h : a≤b) : a.owner≤b.owner := by
  rcases h.lt_or_eq with q|rfl
  · exact le_of_lt_or_eq (((compare _ _).mp q).imp_right And.left)
  exact le_rfl

theorem band_le (h : a≤b) (p : a.owner=b.owner) : a.band≤b.band := by
  rcases h.lt_or_eq with q|rfl
  · exact le_of_lt_or_eq ((((compare _ _).mp q).resolve_left p.not_lt).2.imp_right And.left)
  exact le_rfl

theorem digit_le (h : a≤b) (p : a.owner=b.owner) (l : a.band=b.band) : a.digit≤b.digit := by
  rcases h.lt_or_eq with q|rfl
  · have k := ((((compare _ _).mp q).resolve_left p.not_lt).2.resolve_left l.not_lt).2
    exact le_of_lt_or_eq (k.imp_right And.left)
  exact le_rfl

theorem early_owner (w : a.owner<b.owner) : a<b := (compare _ _).mpr (.inl w)
theorem early_band (p : a.owner=b.owner) (w : a.band<b.band) : a<b :=
  (compare _ _).mpr (.inr ⟨p,.inl w⟩)
theorem early_digit (p : a.owner=b.owner) (l : a.band=b.band) (w : a.digit<b.digit) : a<b :=
  (compare _ _).mpr (.inr ⟨p,.inr ⟨l,.inl w⟩⟩)
theorem early_slot (p : a.owner=b.owner) (l : a.band=b.band) (d : a.digit=b.digit)
    (w : a.slot<b.slot) : a<b :=
  (compare _ _).mpr (.inr ⟨p,.inr ⟨l,.inr ⟨d,w⟩⟩⟩)


theorem cheap (p : a.owner=b.owner) (w : a.fee<b.fee) : a<b :=
  (lt_fee _ _).mpr (.inr ⟨p,.inl w⟩)

theorem fee_le (h : a≤b) (p : a.owner=b.owner) : a.fee≤b.fee := by
  rcases h.lt_or_eq with q|rfl
  · exact le_of_lt_or_eq ((((lt_fee _ _).mp q).resolve_left p.not_lt).2.imp_right And.left)
  exact le_rfl

theorem at_most (b : Fin m) (p : Moment B m) (l : p.band≤b) :
    p.fee≤(toLex (b,high B) : Price B m) := by
  by_contra! h
  rw [fee,Prod.Lex.lt_iff] at h
  obtain ⟨_,i,_,w⟩ := h.resolve_left l.not_gt
  exact (Canonical.le_height B.H _).not_gt w

end Moment

#print axioms Moment.compare
end
end YNext.Inside.Language.Multi
