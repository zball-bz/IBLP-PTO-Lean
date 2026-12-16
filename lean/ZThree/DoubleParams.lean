import ZThree.DoubleLanguage

/-! Width bounds all free assignments, including the membership
parameters of a formula with a nonempty prefix. Consequently in a
countable interpretation the coverage requirements are countable. -/
namespace GapStudy.ThreeSort.Double
open Function
variable {M : Model} {k : Kind} {p q : Front} {ρ η : Env M} {r n m : ℕ}
open Tagged
variable {P Q : M.F → Prop}

theorem fixed.mono (h : fixed P ρ n) (s : ∀ x, P x → Q x) : fixed Q ρ n :=
  fun _ g => s _ (h _ g)
theorem fixed.decrease (h : fixed P ρ n) (l : m≤n) : fixed P ρ m :=
  fun _ b => h _ (b.trans_le l)
theorem fixed.bind (h : fixed P ρ n) (x : M.Val k) : fixed P (ρ.bind k x) n := by
  cases k <;> exact h
theorem fixed.top (h : fixed P ρ n) {a : M.F} (e : P a) : fixed P (ρ.top a) n := by
  intro i b
  cases i with
  | zero => exact e
  | succ j => exact h j (Nat.lt_of_succ_lt b)

def Same (ρ η : Env M) (n : ℕ) :=
  ∀ i, i<n → ρ.n i=η.n i ∧ ρ.r i=η.r i ∧ ρ.f i=η.f i

namespace Same
variable (s : Same ρ η n)
include s
theorem mono (l : m≤n) : Same ρ η m := fun _ g => s _ (g.trans_le l)
theorem bind (x : M.Val k) : Same (ρ.bind k x) (η.bind k x) n := by
  intro i b
  obtain ⟨e,r,h⟩ := s _ b
  cases k with
  | num =>
    refine ⟨?_,r,h⟩
    cases i with
    | zero => rfl
    | succ i => exact (s _ (Nat.lt_of_succ_lt b)).1
  | real =>
    refine ⟨e,?_,h⟩
    cases i with
    | zero => rfl
    | succ i => exact (s _ (Nat.lt_of_succ_lt b)).2.1
theorem top (a : M.F) : Same (ρ.top a) (η.top a) n := by
  intro i b
  refine ⟨(s _ b).1,(s _ b).2.1,?_⟩
  cases i with
  | zero => rfl
  | succ i => exact (s _ (Nat.lt_of_succ_lt b)).2.2
end Same

theorem low_agree (p : Low) (s : Same ρ η (lowWidth p)) : p.eval ρ ↔ p.eval η := by
  induction p generalizing ρ η with
  | eq i j =>
    rw [Low.eval,Low.eval,(s i (by rw [lowWidth];omega)).1,(s j (by rw [lowWidth];omega)).1]
  | rel l i j =>
    rw [Low.eval,Low.eval,(s i (by rw [lowWidth];omega)).1,(s j (by rw [lowWidth];omega)).1]
  | mem i j =>
    rw [Low.eval,Low.eval,(s i (by rw [lowWidth];omega)).1,(s j (by rw [lowWidth];omega)).2.1]
  | elem i j =>
    rw [Low.eval,Low.eval,(s i (by rw [lowWidth];omega)).2.1,(s j (by rw [lowWidth];omega)).2.2]
  | neg _ ih => exact not_congr (ih s)
  | and p q ih jh => exact and_congr (ih (s.mono (Nat.le_max_left ..))) (jh (s.mono (Nat.le_max_right ..)))
  | all k p ih => exact forall_congr' fun x => ih (s.bind x)

theorem read_agree (p : Front) (s : Same ρ η (span p)) : read P ρ p ↔ read P η p := by
  induction p generalizing ρ η with
  | leaf p => exact low_agree p s
  | bind b p ih =>
    rw [span_bind] at s
    cases b with
    | false => exact exists_congr fun a => and_congr_right fun _ => ih (s.top a)
    | true => exact forall_congr' fun a => imp_congr_right fun _ => ih (s.top a)

abbrev Values (M : Model) := M.N × M.R × M.F
abbrev Checks (M : Model) := Kind × Front × Front × List (Values M)

noncomputable def defaultValues (M : Model) : Values M :=
  (Classical.choice M.num,Classical.choice M.real,Classical.choice M.fam)
noncomputable def fromList (u : List (Values M)) : Env M :=
  let a := fun i : ℕ => u[i]?.getD (defaultValues M)
  ⟨fun i => (a i).1,fun i => (a i).2.1,fun i => (a i).2.2⟩

theorem trim (ρ : Env M) (n : ℕ) : ∃ u, Same (fromList u) ρ n := by
  let a := fun i : Fin n => (ρ.n i,ρ.r i,ρ.f i)
  refine ⟨List.ofFn a,?_⟩
  intro i h
  have l : i<(List.ofFn a).length := by simpa
  simp only [fromList,List.getElem?_eq_getElem l,List.getElem_ofFn,Option.getD_some,a,and_self]

theorem checks_countable [Countable M.N] [Countable M.R] [Countable M.F] :
    Countable (Checks M) := by unfold Checks Values;infer_instance

#print axioms checks_countable
#print axioms read_agree
end GapStudy.ThreeSort.Double
