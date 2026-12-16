import Carry.Shadow

/-! Subsequence maps commute with a chosen input copy and preserve
all accessible moving root positions on old pairs. -/
namespace OneY.PairPTO.Window.Relax.Pocket
open Neighbour (Good)
open Price (old liftPrice)
variable {r n m b c u k i j x y z p l q t : ℕ} {D E F : Scores} {f g : ℕ → ℕ}

def slide (f : ℕ → ℕ) (c u z : ℕ) :=
  if z<u then f z else old (f c) (f u) (f (z-(u-c)))

theorem head (f : ℕ → ℕ) (c : ℕ) (xu : x<u) :
    slide f c u x=f x := if_pos xu

theorem tail (h : StrictMono f) (cu : c<u) (x : ℕ) :
    slide f c u (old c u x)=old (f c) (f u) (f x) := by
  by_cases l : x<c
  · rw [Price.old_of_lt l,head f _ (l.trans cu),Price.old_of_lt (h l)]
  rw [Price.old_of_ge (by omega : c≤x),slide,if_neg (by omega),Nat.add_sub_cancel]

theorem tail_add (h : StrictMono f) (cu : c<u) (v : u≤x) :
    slide f c u x=f (x-(u-c))+(f u-f c) := by
  rw [slide,if_neg v.not_gt,Price.old_of_ge (h.monotone (by omega : c≤x-(u-c)))]

theorem slide_mono (h : StrictMono f) (cu : c<u) : StrictMono (slide f c u) := by
  intro x y xy
  by_cases a : y<u
  · rw [head f _ a,head f _ (xy.trans a)];exact h xy
  rw [tail_add h cu (by omega : u≤y)]
  by_cases b : x<u
  · rw [head f _ b]
    have := h b
    have := h.monotone (by omega : c≤y-(u-c))
    omega
  rw [tail_add h cu (by omega)]
  exact Nat.add_lt_add_right (h (by omega)) _

theorem moveRead (h : StrictMono f) (cu : c<u)
    (v : ∀ q, q<l → f q<t) (e : p<liftPrice c u l) :
    slide f c u p<liftPrice (f c) (f u) t := by
  by_cases pc : p<c
  · rw [head f _ (pc.trans cu)]
    exact Budget.weak _ _ (v p (by unfold liftPrice at e;split at e <;> omega))
  have z : f c<t := v c (by unfold liftPrice at e;split at e <;> omega)
  rw [liftPrice,if_neg z.not_ge]
  by_cases pu : p<u
  · rw [head f _ pu]
    have := h pu;omega
  rw [tail_add h cu (by omega)]
  exact Nat.add_lt_add_right (v _ (by unfold liftPrice at e;split at e <;> omega)) _

def fee (f : ℕ → ℕ) (r k p : ℕ) := if k<r then f p else p

theorem Map.fee (a : Map r n m D E f) (cu : c<u) (un : u<n)
    (kr : k≤r) (v : p<D k c u) (legal : Legal r D k p c) :
    Pocket.fee f r k p<E k (f c) (f u) ∧ Legal r E k (Pocket.fee f r k p) (f c) := by
  rcases kr.eq_or_lt with eq|e
  · subst k;rw [Pocket.fee,if_neg (Nat.lt_irrefl _)];exact ⟨v.trans_le (a.top cu.le un),.inl rfl⟩
  obtain ⟨pc,b⟩ := legal.resolve_left e.ne
  have l := a.mono.monotone pc
  have j := a.read e pc (cu.trans un) (by omega : p<D k p c)
  have m := a.tgt.1 e.le l (a.inside (cu.trans un))
  rw [Pocket.fee,if_pos e]
  exact ⟨a.read e cu.le un v,.inr ⟨l,by omega⟩⟩

theorem raw (a : Good r n D) (cu : c<u) (un : u<n) (kr : k≤r) (v : p<D k c u) :
    Map r n (n+(u-c)) D (update r D c u k p) (old c u) := by
  refine ⟨Clock.monotone c u,(Price.old_of_ge (cu.trans un).le).le,
    a,a.next cu un kr v,?_,?_⟩
  · intro i x y t hi xy yb z
    rw [update,if_pos hi,Prices.copy]
    exact (a.2.1 hi).preserve cu xy yb z
  intro x y xy _
  rw [Clock.oldTop cu kr xy]

#print axioms moveRead
#print axioms raw
end OneY.PairPTO.Window.Relax.Pocket
