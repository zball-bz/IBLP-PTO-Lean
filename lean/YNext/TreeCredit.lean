import YNext.TreeRestore

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}

/-! During alignment each move inserts the very next target leaf.
Delayed obligations to the left of the current frontier are needed
only at target leaves. Leaves at and beyond the frontier retain
every strict successor condition, including addresses not in the
master column. -/
open Row (bump)

def Credit (F : Frame) (c : ℕ) (S : Finset Row) (a : Row) :=
  ∀ ⦃y t j⦄, F.arrow t c y → bump t j<F.limit →
    a≤t ∨ bump t j∈S → In F y (bump t j)

theorem Credit.later {S : Finset Row} (v : Credit F c S a) (e : a≤b) : Credit F c S b :=
  fun _ _ _ u t h => v u t (h.imp_left e.trans)

theorem Strict.credit (g : Strict F K) (S : Finset Row) (c : ℕ) (a : Row) : Credit F c S a :=
  fun _ _ _ e v _ => g.grows e v

namespace Push
variable (p₀ : Push F K c a l) {S : Finset Row} (h₀ : Credit F c S a)
local notation "G" => extend F c a l
local notation "B" => Branch F c a
local notation "M" => move F c a l
include p₀ h₀

theorem new_paid (t : (G).arrow (bump a l) c y)
    (q : bump (bump a l) j<F.limit) : In G y (bump (bump a l) j) := by
  have r := p₀.echo.mp t
  have m := (Row.bump_monotone j (Row.lt_bump a l).le).trans_lt q
  have w := h₀ r m (.inl le_rfl)
  refine info.mpr (.inr ⟨_,w,?_⟩)
  rw [act (show B y from .inr r),skip_bump le_rfl,skip_at]

theorem old_paid (m : In F c t) (v : F.arrow t c y)
    (pos : ∀ b∈S, a<b → bump a l≤b)
    (q : bump t j<F.limit) (p : bump a l≤t ∨ bump t j∈S) :
    In G y (bump t j) := by
  have old := h₀ v q (p.imp_left (Row.lt_bump _ _).le.trans)
  rcases le_or_gt (bump t j) a with w|w
  · exact small_leaf old w
  by_cases b : B y
  · suffices bump t j=bump a l ∨ bump a (l+1)≤bump t j by
      rcases this with h|h
      · exact h.symm ▸ (p₀.fresh b).next.resolve_right
          (ne_of_lt ((Row.bump_strictMono_exponent _ (Nat.lt_succ_self l)).trans_le p₀.cap))
      exact info.mpr (.inr ⟨_,old,unchanged h⟩)
    rcases le_or_gt t a with h|h
    · have s := p.resolve_left (fun e => (Row.lt_bump _ _).not_ge (e.trans h))
      have t := pos _ s w
      rw [←equal_jump h w] at t ⊢
      rcases ((Row.bump_strictMono_exponent _).le_iff_le.mp t).eq_or_lt with rfl|d
      · exact .inl rfl
      exact .inr (Row.bump_mono_exponent _ d)
    exact .inr ((p₀.room.stop m h).trans (Row.lt_bump _ _).le)
  exact info.mpr (.inr ⟨_,old,keep b⟩)

theorem credit (pos : ∀ b∈S, a<b → bump a l≤b) : Credit G c S (bump a l) := by
  intro y t j v q p
  rcases p₀.master.mp (p₀.shape v).2.2.1 with m|rfl
  · exact p₀.old_paid h₀ m ((p₀.source_edge m).mp v) pos q p
  exact p₀.new_paid h₀ v q

end Push
#print axioms Push.credit
end
end YNext.TreeBook
