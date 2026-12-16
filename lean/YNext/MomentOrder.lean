import YNext.MakeTable
/-! Ordering and comparison of the four tags. -/
namespace YNext.Inside.Clock
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {a b c : Moment B m}

namespace Moment

theorem Lt.trans (h : a.Lt b) (t : b.Lt c) : a.Lt c :=
  reflect ((strict h).trans (strict t))

theorem Lt.irrefl (a : Moment B m) : ¬a.Lt a :=
  fun h => Before.irrefl _ (strict h)

instance : LinearOrder (Moment B m) where
  lt := Lt
  le a b := Lt a b ∨ a=b
  le_refl _ := .inr rfl
  le_trans a b c := by
    rintro (p|rfl) (q|rfl)
    · exact .inl (p.trans q)
    · exact .inl p
    · exact .inl q
    · exact .inr rfl
  le_antisymm a b := by
    rintro (p|rfl) (q|v)
    · exact (Lt.irrefl _ (p.trans q)).elim
    · exact v.symm
    all_goals rfl
  lt_iff_le_not_ge a b := by
    constructor
    · refine fun p => ⟨.inl p,?_⟩
      rintro (q|rfl)
      · exact Lt.irrefl _ (p.trans q)
      exact Lt.irrefl _ p
    rintro ⟨p|rfl,q⟩
    · exact p
    exact (q (.inr rfl)).elim
  le_total a b := by
    rcases total a b with h|h|h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    exact .inr (.inl h)
  toDecidableLE := Classical.decRel _

theorem compare (a b : Moment B m) : a<b ↔
    a.owner<b.owner ∨ a.owner=b.owner ∧
    (a.band<b.band ∨ a.band=b.band ∧
      (a.digit<b.digit ∨ a.digit=b.digit ∧ a.slot<b.slot)) := Iff.rfl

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

theorem equal (p : a.owner=b.owner) (l : a.band=b.band) (d : a.digit=b.digit)
    (w : a.slot=b.slot) : a=b := by cases a;cases b;congr

end Moment
end
end YNext.Inside.Clock

