import YNext.TreeFloor

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}
open OmegaY.PTO (old old_lt old_ge old_cut old_strict)
open Row (bump)
variable {S T : ℕ}

/-! There is initially one leaf per band. Every arrow allowed by
column order and source occurrence is present. This includes the
lower auxiliary band and the last high band used by private cuts. -/

def base (K : ℕ) : ℕ→Row
  | 0 => 1
  | i+1 => bump (base K i) K

theorem base_increasing (K : ℕ) : StrictMono (base K) :=
  strictMono_nat_of_lt_succ fun _ => Row.lt_bump _ _

theorem base_coefficient (p : 0<K) (i : ℕ) : (base K i).coeff K=i := by
  induction i with
  | zero =>
    change (Row.ofList [1]).coeff K=0
    exact Row.coeff_ofList_above _ _ p
  | succ i ih => rw [base,Row.coeff_bump_at,ih]

theorem base_height (i : ℕ) (p : K<d) : (base K i).coeff d=0 := by
  induction i with
  | zero =>
    change (Row.ofList [1]).coeff d=0
    exact Row.coeff_ofList_above _ _ (Nat.zero_lt_of_lt p)
  | succ i ih => rw [base,Row.coeff_bump_high p,ih]

theorem base_band (p : 0<K) (i : ℕ) : Table.InBand K i (base K (i+1)) :=
  ⟨base_coefficient p _,fun _ l => base_height _ l⟩

theorem data_low (p : 0<K) (t : Table.InBand K i a)
    (e : i<n) (l : j<K) : bump a j < base K (n+1) := by
  apply Row.lt_iff.mpr
  refine ⟨K,fun d h => ?_,?_⟩
  · rw [Row.coeff_bump_high (l.trans h),t.2 _ h,base_height _ h]
  rw [Row.coeff_bump_high l,t.1,base_coefficient p]
  exact Nat.succ_lt_succ e

def labels (K r : ℕ) : Finset Row := (Finset.range (r+2)).image (base K)

def begin (K r n : ℕ) : Frame where
  width := n
  limit := base K (r+2)
  leaves _ := labels K r
  arrow a x y := x<y ∧ y<n ∧ a∈labels K r

def Dense (F : Frame) :=
  ∀ ⦃x y s⦄, x<y → y<F.width → In F x s → F.arrow s x y

theorem base_at (K : ℕ) (e : i<n+2) : base K i∈labels K n :=
  Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr e,rfl⟩

theorem original (K r n : ℕ) : Dense (begin K r n) :=
  fun _ _ _ p q t => ⟨p,q,t⟩

theorem begin_sound (K r n : ℕ) : Sound (begin K r n) K := by
  have present {a : Row} (t : a∈labels K r) : ∃ i, i<r+2 ∧ base K i=a := by
    obtain ⟨i,b,h⟩ := Finset.mem_image.mp t
    exact ⟨_,Finset.mem_range.mp b,h⟩
  have w : (begin K r n).Ordered := by
    refine ⟨?_,?_,fun _ _ _ h => ⟨h.1,h.2.1,h.2.2,h.2.2⟩,
      fun _ _ _ _ h q _ => ⟨h.1,h.2.1,q⟩,
      fun _ _ _ _ h q => ⟨h.1.trans q.1,q.2.1,h.2.2⟩,?_⟩
    · intro x a _ h
      obtain ⟨i,_,e⟩ := present h
      exact (base_increasing K).monotone (Nat.zero_le i) |>.trans_eq e
    · intro x a _ h
      obtain ⟨i,u,e⟩ := present h
      exact e.symm.trans_lt (base_increasing K u)
    intro x y z a b h q l _
    exact ⟨⟨l,q.1.trans q.2.1,h.2.2⟩,q.1,q.2.1,h.2.2⟩
  refine ⟨w,fun _ _ => base_at K (Nat.zero_lt_succ (r+1)),?_,?_⟩
  · intro x a d _ t l
    obtain ⟨i,_,e⟩ := present t
    exact e ▸ base_height _ l
  intro x a _ t
  obtain ⟨i,g,rfl⟩ := present t
  refine ⟨K,le_rfl,⟨t,?_⟩,?_⟩
  · intro b v l
    obtain ⟨j,_,e⟩ := present v
    exact (base_increasing K).monotone
      (Nat.succ_le_of_lt ((base_increasing K).lt_iff_lt.mp (l.trans_eq e.symm))) |>.trans_eq e
  rcases (Nat.succ_le_of_lt g).lt_or_eq with f|f
  · exact .inl (base_at K f)
  exact .inr (congrArg (base K) f)

#print axioms begin_sound
end
end YNext.TreeBook
