import ZThree.HighReflection

/-! Externally indexed repetitions of high reflection. Each finite
prefix may be used in a fixed derivation; the selector here is
external and is not asserted to be a sequence inside W. -/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
open OneY.PairPTO.ACA.Second
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {a : Obj D} {r : ℕ} {P : Obj D → Prop}

def GoodHeight (W : Scope D) (K : Space D) (a : Obj D) (P : Obj D → Prop) (S : Space D) :=
  W.has (ordinal S) ∧ High W K (ordinal S) ∧ Sub a (level S) ∧ P (level S)

theorem Require.sequence (s : Prepared W (r+1) K) (q : Require W K (r+1) P) (u : W.has a) :
    ∃ f : ℕ → Space D, (∀ i, GoodHeight W K a P (f i)) ∧
      ∀ i j, i<j → f i < f j := by
  let H := {S // GoodHeight W K a P S}
  obtain ⟨S,h,k,v,l⟩ := q.high s u
  let z : H := ⟨S,h,k,v,l⟩
  have g (i : H) : ∃ b : H, i.val < b.val := by
    obtain ⟨t,j,m,r,d⟩ := q.high s (Scope.adj u i.property.1)
    have a' : Sub a (level t) := fun _ p => r _ ((mem_adj _ _ _).mpr (.inl p))
    exact ⟨⟨t,j,m,a',d⟩,inside_ordinal.mp ((mem_level _ _).mp (r _ ((mem_adj _ _ _).mpr (.inr rfl))))⟩
  choose next w using g
  let F : ℕ → H := Nat.rec z (fun _ b => next b)
  have e (i : ℕ) : (F i).val < (F (i+1)).val := w (F i)
  refine ⟨fun i => (F i).val,fun i => (F i).property,?_⟩
  intro i j b
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|l
    · exact e _
    exact Height.Lt.trans (ih l) (e j)

theorem reflecting_sequence (s : Prepared W (r+1) K) (u : W.has a)
    {ps : List Formula} (d : Fragment (r+1) ps) (q : Require W K (r+1) P) :
    ∃ f : ℕ → Space D, (∀ i, GoodHeight W K a P (f i)) ∧
      (∀ i j, i<j → f i < f j) ∧
      ∀ i, ∀ p ∈ ps, ∀ σ, (∀ j, Inside (f i) (σ j)) →
        (Holds W σ p ↔ HoldsSet (level (f i)) σ p) := by
  obtain ⟨f,h,k⟩ := (q.and s.toWorking (formula_require s d)).sequence s u
  exact ⟨f,fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.1,(h i).2.2.2.1⟩,k,
    fun i p m _ v => (h i).2.2.2.2 _ m (level_trans _) _ fun j => (mem_level _ _).mpr (v j)⟩

#print axioms reflecting_sequence
end GapStudy.ThreeSort.Local.Obj
