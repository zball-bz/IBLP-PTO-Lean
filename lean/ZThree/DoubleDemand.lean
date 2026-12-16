import ZThree.DoubleTheory

/-! Countable auxiliary requirements. For compactness we may use
the number predicates on the disjoint family sort as markers.
No such predicates occur in the target theory. -/
namespace GapStudy.ThreeSort.Double
open Function Tagged OneY.PairPTO.ACA.Second Formula
variable {U : Type} {W : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
    {σ : ℕ → U} {ζ : ℕ → U → Prop} {h : Sorted W}
    {s : Slots} {ρ : Env (model h)} {j n d r : ℕ} {g t : Option ℕ}
    {k : Kind} {p q : Front}

noncomputable section
def addr : ℚ → ℕ := Classical.choose (@Countable.exists_injective_nat ℚ countableRat)
theorem addr_inj : Injective addr :=
  Classical.choose_spec (@Countable.exists_injective_nat ℚ countableRat)

def atPoint (i : ℚ) : Option ℕ := some (addr i)
def layer (h : Sorted W) (i : ℚ) : (model h).F → Prop := keep h (atPoint i)

def inhabAx (i : ℚ) : Formula := .ex 0 (.and (tag 2 0) (test (atPoint i) 0))
def nestedAx (i j : ℚ) : Formula := beforeAll (atPoint i) 0 (test (atPoint j) 0)

def truthAx (i : ℚ) (p : Front) : Formula :=
  let s := freeSlots (depth p.full)
  .imp (guards s (span p)) (.imp (guardedParams (atPoint i) s (span p))
    (both (region (atPoint i) p s) (region none p s)))

def closeAx (i j : ℚ) (k : Kind) (p : Front) : Formula :=
  let s := freeSlots (depth p.full+1)
  .imp (guards s (span p)) (.imp (guardedParams (atPoint i) s (span p))
    (write (atPoint i) (atPoint j) k p (depth p.full) s))

theorem inhabAx_iff (h : Sorted W) (ne : ∃ A, D A) (i : ℚ) :
    Valid W D (inhabAx i) ↔ ∃ x, layer h i x := by
  constructor
  · intro b
    obtain ⟨x⟩ := h.F
    obtain ⟨A,u⟩ := ne
    obtain ⟨y,m,t⟩ := b (fun _ => x.val) (fun _ => A) (fun _ => u)
    simp only [tag,Real,update_self] at m
    exact ⟨⟨y,m⟩,(test_iff _ _ _ (update_self _ _ _)).mp t⟩
  rintro ⟨x,e⟩ σ ζ _
  exact ⟨x.val,by simp only [tag,Real,update_self];exact x.property,
    (test_iff _ _ x (update_self _ _ _)).mpr e⟩

theorem nestedAx_iff (h : Sorted W) (ne : ∃ A, D A) (i j : ℚ) :
    Valid W D (nestedAx i j) ↔ ∀ x, layer h i x → layer h j x := by
  constructor
  · intro b x m
    obtain ⟨A,u⟩ := ne
    have t := (beforeAll_real h _ _ _).mp (b (fun _ => x.val) (fun _ => A) (fun _ => u))
    exact (test_iff _ _ x (update_self _ _ _)).mp (t x m)
  intro b σ ζ _
  exact (beforeAll_real h _ _ _).mpr fun x t =>
    (test_iff _ _ x (update_self _ _ _)).mpr (b x t)

theorem truthAx_iff (h : Sorted W) (ne : ∃ A, D A) (i : ℚ) (p : Front) :
    Valid W D (truthAx i p) ↔ Accurate (model h) (layer h i) p := by
  unfold truthAx Accurate
  refine guarded (P:=fun ρ : Env (model h) => fixed (layer h i) ρ (span p) →
    (read (layer h i) ρ p ↔ read (whole _) ρ p)) ne ?_
  intro σ ζ ρ t
  rw [real_imp,both_real]
  exact imp_congr (params_real _ t) (iff_congr (region_real _ p (free_fresh _) t)
    (region_real _ p (free_fresh _) t))

theorem closeAx_iff (h : Sorted W) (ne : ∃ A, D A) (i j : ℚ) (k : Kind) (p : Front) :
    Valid W D (closeAx i j k p) ↔ Closure (model h) (layer h i) (layer h j) k p := by
  unfold closeAx Closure
  refine guarded (P:=fun ρ : Env (model h) => fixed (layer h i) ρ (span p) →
    finds (layer h i) (layer h j) ρ k p) ne ?_
  intro σ ζ ρ t
  rw [real_imp]
  exact imp_congr (params_real _ t) (write_real _ _ k p le_rfl (free_fresh _) t)

end
#print axioms truthAx_iff
#print axioms closeAx_iff
end GapStudy.ThreeSort.Double
