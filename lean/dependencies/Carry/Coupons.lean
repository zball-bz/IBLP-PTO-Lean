import Carry.Redeem

/-! There is a separate private game before each semantic point
and at the right end. Renewing one of them preserves all the rest. -/
namespace OneY.PairPTO.Window.Relax.Pocket
open Neighbour (Good)
open Budget (S Track)
variable {r n m b c u k i j x y z p l q t w v : ℕ} {D E F G : Scores}
  {f g : ℕ → ℕ} {P Q : ℕ × Scores}

def slot (B x : ℕ) := (B+2)*x
theorem width (B x : ℕ) : S B x=slot B x+(B+1) := rfl

structure Loaded (r n m : ℕ) (V E : Scores) (P Q : ℕ × Scores) (j : ℕ)
    (f : ℕ → ℕ) : Prop where
  link : Map r (S 0 n) m V E f
  full : ∀ ⦃x⦄, x≤n → j≤x → Fund r m E (f (2*x)) (f (S 0 x)) P
  ready : ∀ ⦃x⦄, x≤n → x<j → ∃ t, (∀ y, y<2*x → f y<t) ∧ t<f (2*x) ∧
      Fund r m E t (f (2*x)) Q ∧ ∀ i, i<r → t<E i t (f (2*x))

theorem Loaded.next (h : Loaded r n m D E P Q j f) (step : test r Q P) (b : j≤n) :
    ∃ z G g, Kept r m E z G ∧ Loaded r n z D G P Q (j+1) g := by
  obtain ⟨z,G,g,k,a,e,y,live,u⟩ := redeem (h.full b le_rfl) step
  refine ⟨z,G,g ∘ f,k,h.link.trans a,fun _ xn l => (h.full xn (by omega)).map a,?_⟩
  intro x xn xj
  rcases (Nat.le_of_lt_succ xj).eq_or_lt with same|earlier
  · subst x
    refine ⟨_,?_,y,live,u⟩
    intro t lt
    rw [Function.comp_apply,e _ (h.link.mono lt)]
    exact h.link.mono lt
  obtain ⟨t,front,l,w,s⟩ := h.ready xn earlier
  refine ⟨g t,fun i q => a.mono (front i q),a.mono l,w.map a,?_⟩
  intro i ir
  exact a.read ir l.le (h.link.inside (by unfold S;omega : 2*x<S 0 n)) (s i ir)

theorem Loaded.all (h : Loaded r n m D E P Q 0 f) (step : test r Q P) (b : j≤n+1) :
    ∃ z G g, Kept r m E z G ∧ Loaded r n z D G P Q j g := by
  induction j with
  | zero => exact ⟨_,_,_,.refl,h⟩
  | succ j ih =>
    obtain ⟨_,_,_,a,v⟩ := ih (by omega)
    obtain ⟨_,_,_,p,u⟩ := v.next step (by omega)
    exact ⟨_,_,_,Clock.trans a p,u⟩

/-- Insert the renewed heads as the first columns of the groups.
A monotone map is extended linearly beyond its finite domain. -/
def braid (n : ℕ) (f a : ℕ → ℕ) (p : ℕ) :=
  if p≤S 1 n then
    if p%3=0 then a (p/3) else f (p-p/3-1)
  else f (S 0 n)+(p-S 1 n)

theorem first (a f : ℕ → ℕ) (xn : x≤n) :
    braid n f a (3*x)=a x := by
  unfold braid S
  split_ifs <;> first | omega | congr 1;omega

theorem second (a f : ℕ → ℕ) (xn : x≤n) :
    braid n f a (3*x+1)=f (2*x) := by
  unfold braid S
  split_ifs <;> first | omega | congr 1;omega

theorem third (a f : ℕ → ℕ) (xn : x≤n) :
    braid n f a (S 1 x)=f (S 0 x) := by
  unfold braid S
  split_ifs <;> first | omega | congr 1;omega

theorem braid_mono (s : StrictMono f) (a : ℕ → ℕ)
    (start : ∀ x, x≤n → a x<f (2*x))
    (before : ∀ x, x≤n → ∀ y, y<2*x → f y<a x) : StrictMono (braid n f a) := by
  apply strictMono_nat_of_lt_succ
  intro p
  by_cases l : S 1 n<p
  · unfold braid;rw [if_neg (by omega),if_neg (by omega)];omega
  by_cases j : p=S 1 n
  · subst p;rw [third a f le_rfl]
    rw [braid,if_neg (by omega)];omega
  let x := p/3
  have px : p=3*x ∨ p=3*x+1 ∨ p=3*x+2 := by unfold x;omega
  have xn : x≤n := by unfold S at *;omega
  rcases px with e|e|e
  · rw [e,first a f xn,second a f xn];exact start x xn
  · rw [e,second a f xn,show 3*x+1+1=S 1 x by rfl,third a f xn]
    exact s (by unfold S;omega)
  · have z : x+1≤n := by unfold S at *;omega
    rw [e,show 3*x+2+1=3*(x+1) by omega,first a f z,show 3*x+2=S 1 x by rfl,third a f xn]
    exact before _ z _ (by unfold S;omega)

#print axioms Loaded.all
#print axioms braid_mono
end OneY.PairPTO.Window.Relax.Pocket
