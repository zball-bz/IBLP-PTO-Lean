import ZThree.DoubleCut

/-! A double definition is given by two existential-front formulas,
the second intended to define the complement. Quantifying over a
family region leaves the number and real quantifiers unchanged. -/
namespace GapStudy.ThreeSort.Double
open Function
variable {M : Model} {k : Kind} {p q : Front} {ρ η : Env M} {r n m : ℕ}
open Tagged

deriving instance Countable for Kind
deriving instance Countable for Low
deriving instance Countable for Front

def read (P : M.F → Prop) (ρ : Env M) : Front → Prop
  | .leaf p => p.eval ρ
  | .bind false p => ∃ a, P a ∧ read P (ρ.top a) p
  | .bind true p => ∀ a, P a → read P (ρ.top a) p

def room (M : Model) (P : M.F → Prop) : (k : Kind) → M.Out k → Prop
  | .num, _ => True
  | .real, x => P x

def finds (P Q : M.F → Prop) (ρ : Env M) (k : Kind) (p : Front) :=
  ∃ y : M.Out k, room M Q k y ∧ ∀ x, M.belongs k x y ↔ read P (ρ.bind k x) p

def decides (P : M.F → Prop) (ρ : Env M) (k : Kind) (p q : Front) :=
  ∀ x, read P (ρ.bind k x) p ↔ ¬read P (ρ.bind k x) q

def co (r : ℕ) (p : Front) := blocks false p.signs ≤ r
def small (r : ℕ) (p : Front) := p.level ≤ r ∨ co r p
def span (p : Front) := width p.full
def fixed (P : M.F → Prop) (ρ : Env M) (n : ℕ) := ∀ i, i < n → P (ρ.f i)
def whole (M : Model) : M.F → Prop := fun _ => True

def DeltaCA (M : Model) (r : ℕ) :=
  ∀ k p q, co (r+1) p → co (r+1) q → ∀ ρ : Env M,
    decides (whole M) ρ k p q → finds (whole M) (whole M) ρ k p

variable {P Q : M.F → Prop} {b : Bool}

@[simp] theorem read_whole (p : Front) (ρ : Env M) : read (whole M) ρ p ↔ p.eval ρ := by
  induction p generalizing ρ with
  | leaf => rfl
  | bind b _ ih => cases b <;> simp [read,whole,Front.eval,quantify,ih]

theorem finds_whole (ρ : Env M) (k : Kind) (p : Front) :
    finds (whole M) (whole M) ρ k p ↔ Realizes k ρ (fun η => p.full.eval η) := by
  cases k <;> simp only [finds,room,whole,Realizes,Front.full_eval,true_and] <;>
    exact exists_congr fun _ => forall_congr' fun _ => iff_congr Iff.rfl (read_whole _ _)

@[simp] theorem span_bind (p : Front) (b : Bool) : span (.bind b p)=span p := by
  cases b <;> rfl

theorem blocks_shift (b : Bool) (s : List Bool) :
    blocks (!b) s ≤ blocks b s+1 := by
  cases s with
  | nil => simp [blocks]
  | cons c s => cases b <;> cases c <;> simp [blocks,flips] <;> omega

theorem same_cost (b : Bool) (p : Front) :
    blocks b (.bind b p : Front).signs=max 1 (blocks b p.signs) := by
  simp only [Front.signs,blocks]
  by_cases e : p.signs=[] <;> simp [e,flips]

theorem other_cost (b : Bool) (p : Front) :
    blocks (!b) (.bind b p : Front).signs=blocks b (.bind b p : Front).signs+1 := by
  cases b <;> simp [blocks,Front.signs,flips] <;> omega

theorem small.tail (h : small r (.bind b p)) : small r p := by
  unfold small Front.level co at h ⊢
  cases b
  · right
    have k := other_cost false p
    have l := same_cost false p
    rw [Bool.not_false] at k
    omega
  left
  have k := other_cost true p
  have l := same_cost true p
  rw [Bool.not_true] at k
  omega

theorem co.tail (h : co r (.bind false p)) : co r p := by
  unfold co at h ⊢
  rw [same_cost] at h;omega

theorem co.head (h : co (r+1) (.bind true p)) : small r (.bind true p) := by
  have e := other_cost true p
  rw [Bool.not_true] at e
  unfold co at h
  exact .inl (by unfold Front.level;omega)

theorem DeltaCA.level (u : DeltaCA M r) : LevelCA M r := by
  intro k p h ρ
  have a : co (r+1) p := (blocks_shift true _).trans (Nat.succ_le_succ h)
  have b : co (r+1) p.negate := by
    unfold co
    rw [Front.negate_signs]
    have e := flip_not true p.signs
    rw [Bool.not_true] at e
    rw [blocks]
    split
    · exact Nat.zero_le _
    next l =>
      rw [e]
      unfold Front.level blocks at h
      split at h
      · next t => simp [t] at l
      omega
  apply (finds_whole ρ k p).mp
  exact u k p p.negate a b ρ fun x => by simp [Front.negate_eval]

#print axioms DeltaCA.level
end GapStudy.ThreeSort.Double
