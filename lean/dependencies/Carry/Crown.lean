import Carry.Tally

/-! A finite initial seed with two real columns, regardless of how many
columns are needed for padding and for the final rank argument. -/
namespace OneY.PairPTO.Window.Relax.Narrow
open Ordinal Priority
variable {r H J n c u k i p x y t : ℕ} {D E : Scores}

def floor (r J i x : ℕ) := if i<r then x+1 else min J (x+1)

structure Crown (r J c : ℕ) (D : Scores) : Prop where
  early : J≤c
  high : J+1 ≤ D r c (c+1)
  reads : ∀ ⦃i x y⦄, i≤r → x≤y → y<c+2 → floor r J i x ≤ D i x y

theorem root (r J : ℕ) : Crown r J J Scores.initial := by
  refine ⟨le_rfl,le_rfl,?_⟩
  intro i x y hi xy b
  unfold floor Scores.initial;split <;> omega

theorem lift_floor (jc : J≤c) (h : floor r J i x≤D i x y) :
    floor r J i (Price.old c (c+1) x) ≤ row r c (c+1) i D x y := by
  unfold floor at *
  unfold row Price.old
  by_cases ir : i<r
  · simp only [if_pos ir] at *
    unfold Price.liftPrice
    split_ifs <;> omega
  simp only [if_neg ir] at *
  split <;> omega

theorem Crown.later (s : Crown r J c D) :
    Crown r J (c+1) (update r D c (c+1) r J) := by
  refine ⟨by have := s.early;omega,?_,?_⟩
  · rw [formula le_rfl le_rfl]
    simpa [row,show c+1+1-1=c+1 by omega] using s.high
  intro i x y hi xy hy
  rw [formula hi le_rfl]
  split
  · exact s.reads hi xy (by omega)
  split
  · exact s.reads hi (by omega) (by omega)
  split
  · have e : x=c := by omega
    subst x
    have z := s.early
    refine le_min (le_min ?_ (s.reads hi (by omega) (by omega))) ?_
    · unfold floor Prices.cap;split_ifs <;> omega
    have f := lift_floor s.early (s.reads (x:=c) (y:=y-(c+1-c)) hi (by omega) (by omega))
    exact le_trans (by unfold floor Price.old;split_ifs <;> omega) f
  have f := lift_floor s.early (s.reads (x:=x-(c+1-c)) (y:=y-(c+1-c))
    hi (by omega) (by omega))
  rwa [show Price.old c (c+1) (x-(c+1-c))=x by unfold Price.old;split <;> omega] at f

theorem stack (r J m : ℕ) :
    ∃ D e, Prep r (J+2) Scores.initial (J+m+2) D e ∧ Crown r J (J+m) D := by
  induction m with
  | zero => exact ⟨_,_,.refl,root _ _⟩
  | succ m ih =>
    obtain ⟨D,e,h,s⟩ := ih
    have a := Prep.step h (Nat.lt_succ_self _) (Nat.lt_succ_self _) (Nat.lt_succ_self r) s.high
    rw [show J+m+2+(J+m+1-(J+m))=J+(m+1)+2 by omega] at a
    exact ⟨_,_,a,s.later⟩

theorem Crown.record (s : Crown r H c D) (hc : H+2≤c) (r0 : 0<r) :
    Mark (right r H) 0 (H+2) D := by
  refine ⟨show H+1<H+2 by omega,rfl,?_,?_⟩
  · change Holds r H (H+2) Prices.full D
    intro i x y hi xy yn _
    apply le_trans _ (s.reads (Nat.le_of_lt_succ hi) (Nat.succ_le_succ xy) (by omega))
    unfold readAt clip fee floor Prices.full;split_ifs <;> omega
  change 0<D 0 (H+1+1) (H+2+1)
  apply lt_of_lt_of_le _ (s.reads r0.le (by omega) (by omega))
  simp [floor,r0]

theorem Crown.static (s : Crown 0 (H+1) c D) (hc : H+2≤c) :
    Relax.Mark (right 0 H) 0 (H+2) D := by
  refine ⟨show H+1<H+2 by omega,rfl,?_,?_⟩
  · change Relax.Holds 0 H (H+2) Prices.full D
    intro i x y hi xy yn _
    apply le_trans _ (s.reads (Nat.le_of_lt_succ hi) (Nat.succ_le_succ xy) (by omega))
    unfold clip floor Prices.full;split_ifs <;> omega
  change 0<D 0 (H+1+1) (H+2+1)
  apply lt_of_lt_of_le _ (s.reads le_rfl (by omega) (by omega))
  unfold floor;split <;> omega

#print axioms stack
#print axioms Crown.record
end OneY.PairPTO.Window.Relax.Narrow
