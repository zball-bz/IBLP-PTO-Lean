import ThreeSort.Prenex

/-! Alternating family blocks. Empty leading blocks are allowed.
For an empty prefix the cost is zero, and for a nonempty one we
count its runs plus one if it starts on the wrong side. -/
namespace GapStudy.ThreeSort

def flips : Bool → List Bool → ℕ
  | _, [] => 0
  | b, c::s => (if b=c then 0 else 1) + flips c s

def blocks (b : Bool) (s : List Bool) : ℕ :=
  if s = [] then 0 else 1 + flips b s

theorem flips_le (b : Bool) (s : List Bool) : flips b s ≤ s.length := by
  induction s generalizing b with
  | nil => simp [flips]
  | cons c s ih =>
    specialize ih c
    rw [flips,List.length_cons]
    split <;> omega

theorem blocks_le (b : Bool) (s : List Bool) : blocks b s ≤ s.length+1 := by
  have := flips_le b s
  rw [blocks]
  split <;> omega

theorem flip_not (b : Bool) (s : List Bool) :
    flips (!b) (s.map Bool.not) = flips b s := by
  induction s generalizing b <;> simp [flips, *]

def Front.level (p : Front) := blocks true p.signs

theorem Front.zero_iff (p : Front) : p.level = 0 ↔ ∃ q, p = .leaf q := by
  cases p with
  | leaf q => simp [level,blocks,signs]
  | bind b q =>
    simp only [level,signs,blocks,List.cons_ne_nil,if_false,reduceCtorEq,exists_false,iff_false]
    omega

theorem Front.negate_level (p : Front) : p.negate.level = blocks false p.signs := by
  have h := flip_not false p.signs
  simp only [Bool.not_false] at h
  simp [level,blocks,h]

theorem Full.level_le (p : Full) : p.normalize.level ≤ p.cost+1 := by
  rw [←p.length_exact]
  exact blocks_le _ _

theorem Front.normalize_signs (p : Front) : p.full.normalize.signs = p.signs := by
  induction p with
  | leaf => rfl
  | bind b p ih =>
    cases b <;> simp [full,Full.exF,Full.normalize,signs,ih,List.map_map,Function.comp_def]

variable {M : Model} {i j : ℕ}
def Comprehension (M : Model) (k : Kind) (p : Full) : Prop :=
  ∀ ρ : Env M, Realizes k ρ (fun η => p.eval η)

def FullCA (M : Model) : Prop := ∀ k p, Comprehension M k p

def LevelCA (M : Model) (i : ℕ) : Prop :=
  ∀ k (p : Front), p.level ≤ i → Comprehension M k p.full

theorem LevelCA.weaken (t : LevelCA M j) (l : i ≤ j) : LevelCA M i :=
  fun k p d => t k p (Nat.le_trans d l)

theorem LevelCA.low (t : LevelCA M i) : LowCA M :=
  fun k p => t k (.leaf p) (Nat.zero_le _)

theorem zero_iff : LevelCA M 0 ↔ LowCA M := by
  refine ⟨LevelCA.low,?_⟩
  intro h k p d
  obtain ⟨q,rfl⟩ := p.zero_iff.mp (Nat.eq_zero_of_le_zero d)
  exact h k q

theorem normal_iff (s : Singles M) (k : Kind) (p : Full) :
    Comprehension M k p.normalize.full ↔ Comprehension M k p := by
  unfold Comprehension Realizes
  simp only [Front.full_eval,Full.correct s]

theorem normalized_ca (t : LevelCA M i) (k : Kind) (p : Full)
    (l : p.normalize.level ≤ i) : Comprehension M k p :=
  (normal_iff t.low.singles k p).mp (t k _ l)

theorem equal_models : FullCA M ↔ ∀ j, LevelCA M (j+1) := by
  constructor
  · exact fun h _ k p _ => h k p.full
  intro h k p
  exact normalized_ca (h p.cost) k p p.level_le

def supportBound (l : List Full) : ℕ := l.foldr (fun p n => max p.cost n) 0

theorem cost_in {p : Full} {l : List Full} (e : p ∈ l) : p.cost ≤ supportBound l := by
  induction l with
  | nil => cases e
  | cons u l ih =>
    rcases List.mem_cons.mp e with rfl|t
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih t) (Nat.le_max_right _ _)

theorem finite_family (l : List Full) (t : LevelCA M (supportBound l+1)) :
    ∀ p ∈ l, ∀ k, Comprehension M k p :=
  fun p h k => normalized_ca t k p (Nat.le_trans p.level_le (Nat.succ_le_succ (cost_in h)))

#print axioms Front.normalize_signs
#print axioms Full.level_le
#print axioms normalized_ca
#print axioms equal_models
#print axioms finite_family
end GapStudy.ThreeSort
