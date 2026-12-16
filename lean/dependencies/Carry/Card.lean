import Carry.Index

/-! A single static score table is stored in each interval between
logical positions. All copies can do the same static script. -/
namespace OneY.PairPTO.Window.Relax.Clock
open Price (old)
open Budget (Track S tile)
variable {r B b d n m c u k i x y z a p l q j t v g : ℕ} {D E F T U : Scores}

def HoldsAt (r a b : ℕ) (T E : Scores) :=
  ∀ ⦃x y⦄, x≤y → y<b → T 0 x y ≤ E r (a+x) (a+y)

def cards (r B b n : ℕ) (T E : Scores) :=
  ∀ ⦃g⦄, g≤n → HoldsAt r (base B g) b T E

def part (r B b n d j : ℕ) (T U E : Scores) :=
  ∀ ⦃g⦄, g≤n → HoldsAt r (site B d j g)
     (if g<j then b+d else b) (if g<j then U else T) E

theorem begins (v : cards r B b n T E) (d : ℕ) : part r B b n d 0 T U E := by
  intro g l
  simpa [late _ _ (Nat.zero_le _)] using v l

theorem finishes (v : part r B b n d (n+1) T U E) : cards r (B+d) (b+d) n U E := by
  intro g l
  have m : g<n+1 := by omega
  have p := v l
  rwa [early _ m,if_pos m,if_pos m] at p

theorem at_cut (v : part r B b n d j T U E) (jn : j≤n) :
    HoldsAt r (site B d j j) b T E := by
  simpa using v jn

theorem plus (a c u x : ℕ) (gx : u≤x) :
    a+x-(a+u-(a+c))=a+(x-(u-c)) := by omega

theorem copySlot (h : HoldsAt r a b T E) (cu : c<u) (ub : u<b) (p : ℕ) :
    HoldsAt r a (b+(u-c)) (update 0 T c u 0 p) (update r E (a+c) (a+u) r p) := by
  intro x y xy yn
  rw [Priority.formula le_rfl le_rfl,Priority.formula le_rfl le_rfl]
  simp only [row,Prices.cap,Nat.lt_irrefl,↓reduceIte,
    Nat.add_lt_add_iff_left]
  by_cases f : y<u
  · rw [if_pos f,if_pos f]
    exact h xy (f.trans ub)
  rw [if_neg f,if_neg f,plus a c u y (by omega)]
  by_cases xc : x<c
  · rw [if_pos xc,if_pos xc];exact h (by omega) (by omega)
  rw [if_neg xc,if_neg xc]
  by_cases xu : x<u
  · rw [if_pos xu,if_pos xu]
    exact min_le_min (min_le_min le_rfl (h xu.le ub)) (h (by omega) (by omega))
  rw [if_neg xu,if_neg xu,plus a c u x (by omega)]
  exact h (by omega) (by omega)

theorem changes (v : part r B b n (u-c) j T (update 0 T c u 0 p) E)
    (jn : j≤n) (cu : c<u) (ub : u<b) (bB : b≤B) :
    let s := site B (u-c) j j
    part r B b n (u-c) (j+1) T (update 0 T c u 0 p) (update r E (s+c) (s+u) r p) := by
  intro s g gn
  by_cases q : g=j
  · subst g
    rw [if_pos (Nat.lt_succ_self _),if_pos (Nat.lt_succ_self _),constant]
    exact copySlot (at_cut v jn) cu ub p
  have e : (g<j+1)=(g<j) := propext (by omega)
  simp only [e]
  intro x y xy yn
  have ay : y < (if g<j then B+(u-c) else B) := by split_ifs at * <;> omega
  have ax := xy.trans_lt ay
  have l : site B (u-c) j g+x ≤ site B (u-c) j g+y := Nat.add_le_add_left xy _
  dsimp [s]
  rw [←stay j cu (ub.trans_le bB) q ax,←stay j cu (ub.trans_le bB) q ay,
     oldTop (Nat.add_lt_add_left cu (site B (u-c) j j)) le_rfl l]
  exact v gn xy yn

#print axioms changes
end OneY.PairPTO.Window.Relax.Clock
