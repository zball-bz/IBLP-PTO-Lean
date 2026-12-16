import Carry.Equivalence

/-! The restriction does change the set of possible payments on a
reachable table. This is a witness against pointwise equality of the
moves, not a strictness result for ranks. -/
namespace OneY.PairPTO.Window.Relax
variable {r p : ℕ}

def one (r : ℕ) : Scores := update (r+1) Scores.initial 0 1 0 0

def two (r : ℕ) : Scores := update (r+1) (one r) 1 2 0 1

theorem first_cut (r : ℕ) : one r 0 0 1=0 ∧ one r 0 1 2=2 ∧ one r 0 1 1=2 := by
  simp only [one,update,if_pos (Nat.zero_lt_succ r),Prices.copy]
  decide

theorem two_ok (r : ℕ) : Kept (r+1) 2 Scores.initial 4 (two r) := by
  have a : Kept (r+1) 2 Scores.initial 3 (one r) :=
    .step (c:=0) (u:=1) (k:=0) (p:=0) .refl (by decide) (by decide) (by omega)
      (by decide) (Or.inr ⟨le_rfl,rfl⟩)
  exact .step (c:=1) (u:=2) (k:=0) (p:=1) a (by decide) (by decide) (by omega)
    (first_cut r).2.1.ge (.inr ⟨le_rfl,(first_cut r).2.2⟩)

theorem hole (r : ℕ) : two r 0 0 1=0 ∧ two r 0 1 2=1 := by
  simp only [one,two,update,if_pos (Nat.zero_lt_succ r),Prices.copy]
  decide

theorem opened (r : ℕ) :
    ∃ e, Prep (r+1) 2 Scores.initial 5 (update (r+1) (two r) 1 2 0 0) e := by
  obtain ⟨e,a⟩ := (two_ok r).unrestricted
  exact ⟨_,.step (c:=1) (u:=2) (k:=0) (j:=0) a (by decide) (by decide)
    (by omega) (hole r).2.ge⟩

theorem blocked (w : p+1 ≤ two r 0 1 2) : ¬Legal (r+1) (two r) 0 p 1 := by
  rw [(hole r).2] at w
  obtain rfl : p=0 := by omega
  simp [Legal,(hole r).1]

#print axioms two_ok
#print axioms opened
#print axioms blocked
end OneY.PairPTO.Window.Relax
