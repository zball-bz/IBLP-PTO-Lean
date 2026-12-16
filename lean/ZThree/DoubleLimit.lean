import ZThree.DoubleParams

/-! Preservation of both polarities up to r blocks under an
external increasing union. At r+1 only upward transport of the
existential prefix is asserted. -/
namespace GapStudy.ThreeSort.Double
open Function
variable {M : Model} {k : Kind} {p q : Front} {ρ η : Env M} {r n m : ℕ}

def Accurate (M : Model) (P : M.F → Prop) (p : Front) :=
  ∀ ρ, fixed P ρ (span p) → (read P ρ p ↔ read (whole M) ρ p)

def Closure (M : Model) (P Q : M.F → Prop) (k : Kind) (p : Front) :=
  ∀ ρ, fixed P ρ (span p) → finds P Q ρ k p

structure Layers (M : Model) (r : ℕ) (S : ℚ → M.F → Prop) : Prop where
  named : ∀ i, ∃ b, S i b
  nested : ∀ ⦃i j⦄, i≤j → ∀ b, S i b → S j b
  true_at : ∀ i p, small r p → Accurate M (S i) p
  outputs : ∀ ⦃i j⦄, i<j → ∀ k p, Closure M (S i) (S j) k p

variable {S : ℚ → M.F → Prop} {f : ℕ → ℚ} {i : ℚ}

def trace (S : ℚ → M.F → Prop) (f : ℕ → ℚ) (z : M.F) := ∃ n, S (f n) z

namespace Layers
variable (a : Layers M r S) (b : StrictMono f)
include a

theorem enter (i : ℚ) (h : ∃ n, i≤f n) : ∀ z, S i z → trace S f z :=
  let ⟨k,p⟩ := h
  fun z e => ⟨k,a.nested p z e⟩

include b

theorem contained (e : fixed (trace S f) ρ n) : ∃ j, fixed (S (f j)) ρ n := by
  induction n with
  | zero => exact ⟨0,fun i h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨u,h⟩ := ih (e.decrease (Nat.le_succ _))
    obtain ⟨v,d⟩ := e n (Nat.lt_succ_self _)
    refine ⟨max u v,?_⟩
    intro i k
    rcases (Nat.le_of_lt_succ k).eq_or_lt with rfl|l
    · exact a.nested (b.monotone (Nat.le_max_right _ _)) _ d
    exact a.nested (b.monotone (Nat.le_max_left _ _)) _ (h i l)

theorem union_read (s : small r p) (e : fixed (trace S f) ρ (span p)) :
    read (trace S f) ρ p ↔ read (whole M) ρ p := by
  induction p generalizing ρ with
  | leaf => rfl
  | bind c p ih =>
    obtain ⟨n,k⟩ := a.contained b e
    have u := a.true_at (f n) _ s ρ k
    rw [span_bind] at e k
    have same (x) (t : S (f n) x) :
        read (S (f n)) (ρ.top x) p ↔ read (trace S f) (ρ.top x) p :=
      (a.true_at (f n) p s.tail _ (k.top t)).trans
        (ih s.tail (e.top ⟨n,t⟩)).symm
    cases c with
    | false =>
      constructor
      · rintro ⟨x,t,j⟩
        exact ⟨x,trivial,(ih s.tail (e.top t)).mp j⟩
      intro w
      obtain ⟨x,t,j⟩ := u.mpr w
      exact ⟨x,⟨n,t⟩,(same x t).mp j⟩
    | true =>
      constructor
      · intro w
        exact u.mp fun x t => (same x t).mpr (w x ⟨n,t⟩)
      exact fun w x t => (ih s.tail (e.top t)).mpr (w x trivial)

theorem transport (s : co (r+1) p) (e : fixed (S i) ρ (span p))
    (k : fixed (trace S f) ρ (span p)) :
    ((∀ z, S i z → trace S f z) → read (S i) ρ p → read (trace S f) ρ p) ∧
    ((∀ z, trace S f z → S i z) → read (trace S f) ρ p → read (S i) ρ p) := by
  induction p generalizing ρ with
  | leaf => exact ⟨fun _ => id,fun _ => id⟩
  | bind c p ih =>
    cases c with
    | true =>
      have u := (a.true_at i _ s.head ρ e).trans (a.union_read b s.head k).symm
      exact ⟨fun _ => u.mp,fun _ => u.mpr⟩
    | false =>
      rw [span_bind] at e k
      constructor
      · rintro t ⟨x,h,v⟩
        exact ⟨x,t x h,(ih s.tail (e.top h) (k.top (t x h))).1 t v⟩
      rintro t ⟨x,h,v⟩
      exact ⟨x,t x h,(ih s.tail (e.top (t x h)) (k.top h)).2 t v⟩

end Layers
#print axioms Layers.union_read
#print axioms Layers.transport
end GapStudy.ThreeSort.Double
