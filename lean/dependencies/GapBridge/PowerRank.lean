import GapBridge.PowerCap

/-! A change in position i allows arbitrarily many changes in each
lower position. This yields the ordinal lower bound without a chosen
normal-form representation of arbitrary ordinals. -/
namespace OmegaY.PTO.Gap.Power
open Ordinal
open scoped Ordinal
attribute [local instance] ordered
variable {B : ℕ → ℕ → Prop} [IsWellOrder ℕ B] {x y i j : ℕ}

def addAt (x i n : ℕ) := changeDigit x (digit x i + n) i

theorem flat (x i n j : ℕ) (e : j ≠ i) : digit (addAt x i n) j = digit x j := by
  simp [addAt,digit_change,e]

theorem stack (x i n : ℕ)
    (h : ∀ {a b}, At B a b i → typein (cmp B) a + ω ^ typein B i ≤ typein (cmp B) b) :
    typein (cmp B) x + ω ^ typein B i * (n : Ordinal) ≤ typein (cmp B) (addAt x i n) := by
  induction n with
  | zero =>
    have z : addAt x i 0 = x := by
      apply inj
      intro j
      by_cases e : j=i
      · simp [addAt,digit_change,e]
      exact flat _ _ _ _ e
    simp [z]
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
    refine (add_le_add_left ih _).trans (h ⟨?_,?_⟩)
    · simp [addAt,digit_change]
    · intro t l
      have e : t ≠ i := fun d => irrefl (r:=B) i (d ▸ l)
      rw [flat _ _ _ _ e,flat _ _ _ _ e]

theorem raised (p : At B x y i) :
    typein (cmp B) x + ω ^ typein B i ≤ typein (cmp B) y := by
  induction i using (inferInstance : IsWellOrder ℕ B).wf.induction generalizing x y with
  | h i ih =>
    by_cases zero : typein B i = 0
    · rw [zero,opow_zero,← Order.succ_eq_add_one]
      exact Order.succ_le_iff.mpr ((typein_lt_typein _).mpr ⟨i,p⟩)
    apply (Ordinal.add_le_iff (opow_ne_zero _ omega0_ne_zero)).mpr
    intro ξ lt
    obtain ⟨o,ho,k,d⟩ := (lt_omega0_opow zero).mp lt
    obtain ⟨j,rfl⟩ := typein_surj B (ho.trans (typein_lt_type _ _))
    have l : B j i := (typein_lt_typein _).mp ho
    have st := stack (B:=B) x j k (fun a => ih j l a)
    refine (add_lt_add_right d _).trans (st.trans_lt ((typein_lt_typein _).mpr ⟨i,?_,?_⟩))
    · rw [flat _ _ _ _ (show i ≠ j from fun e => irrefl (r:=B) j (e ▸ l))]
      exact p.1
    intro t h
    rw [flat _ _ _ _ (show t ≠ j from fun e => irrefl (r:=B) j (_root_.trans l (show B i j from e ▸ h)))]
    exact p.2 _ h

theorem big (B : ℕ → ℕ → Prop) [IsWellOrder ℕ B] : ω ^ type B ≤ type (cmp B) := by
  have nz : type B ≠ 0 := ne_of_gt (lt_of_le_of_lt bot_le (typein_lt_type B 0))
  apply le_of_forall_lt
  intro ξ lt
  obtain ⟨o,ho,k,d⟩ := (lt_omega0_opow nz).mp lt
  obtain ⟨i,rfl⟩ := typein_surj B ho
  have w := stack (B:=B) 0 i k (fun h => raised h)
  exact d.trans ((le_add_self.trans w).trans_lt (typein_lt_type _ _))

#print axioms big
end OmegaY.PTO.Gap.Power
