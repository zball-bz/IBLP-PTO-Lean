import Carry.Bounded

/-!
Every finite unrestricted history appears with some initial budget.
At width two the sup of the budgeted ranks is nevertheless strictly
less than the unrestricted rank whenever a moving band is present.
-/
namespace OneY.PairPTO.Window.Relax.Budget
variable {r n m b : ℕ} {D E : Scores} {e : ℕ → ℕ} {x y : ℕ × Scores}

theorem fund (t : Prep r n D m E e) (b : ℕ) : ∃ B, Script r B n D b m E := by
  induction t generalizing b with
  | refl => exact ⟨_,.refl⟩
  | step _ cu un ki p ih =>
    obtain ⟨B,z⟩ := ih (b+1)
    exact ⟨_,.more z cu un (Nat.le_of_lt_succ ki) p (Nat.le_succ _) (.inl (Nat.lt_succ_self _))⟩

theorem step_iff (r b : ℕ) (x y : ℕ × Scores) :
    step r y x ↔ ∃ B, move r (b,y) (B,x) := by
  constructor
  · rintro ⟨m,D,e,t,u,f⟩
    subst D
    obtain ⟨B,z⟩ := fund t b
    exact ⟨B,m,z,u⟩
  rintro ⟨_,h⟩
  exact proj h

def Raw (r : ℕ) (x : ℕ × Scores) : List (ℕ × Scores) → Prop
  | [] => True
  | y::ys => step r y x ∧ Raw r y ys

def WithBudget (r b : ℕ) (x : ℕ × Scores) : List (ℕ × Scores) → Prop
  | [] => True
  | y::ys => ∃ d, move r (d,y) (b,x) ∧ WithBudget r d y ys

theorem every (r : ℕ) (x : ℕ × Scores) (xs : List (ℕ × Scores)) :
    Raw r x xs ↔ ∃ b, WithBudget r b x xs := by
  induction xs generalizing x with
  | nil => exact ⟨fun _ => ⟨0,trivial⟩,fun _ => trivial⟩
  | cons y ys ih =>
    rw [Raw,ih]
    constructor
    · rintro ⟨p,d,u⟩
      obtain ⟨B,t⟩ := (step_iff _ d _ _).mp p
      exact ⟨B,d,t,u⟩
    rintro ⟨B,e⟩
    obtain ⟨d,t,v⟩ := e
    exact ⟨proj t,d,v⟩

theorem failure (r : ℕ) :
    (∀ xs, Raw (r+1) (start 2) xs ↔ ∃ b, WithBudget (r+1) b (start 2) xs) ∧
    (⨆ b, rank (r+1) 2 b) < cost (r+1) 2 := ⟨every _ _,jump r⟩

#print axioms fund
#print axioms every
#print axioms failure
end OneY.PairPTO.Window.Relax.Budget
