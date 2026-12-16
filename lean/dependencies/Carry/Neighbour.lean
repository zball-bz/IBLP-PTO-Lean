import Carry.Jump

/-!
Permit the first position after a full ancestor, and also the fixed
price zero. A physical column at address 0 is reserved. S x and S x+1
are the two columns of the logical position x.
-/
namespace OneY.PairPTO.Window.Relax.Neighbour
open Price (old liftPrice)
variable {r H n m c u k i x y a p l q j t : ℕ} {D E : Scores} {M P : Price}

def S (x : ℕ) := 2*x+1
theorem S_lt {x y} : S x < S y ↔ x<y := by unfold S;omega
theorem S_le {x y} : S x ≤ S y ↔ x≤y := by unfold S;omega
theorem S_old (cu : c<u) (t1 : t≤1) (x : ℕ) :
    old (S c) (S u) (S x+t)= S (old c u x)+t := by
  unfold S old;split_ifs <;> omega

theorem SP (cu : c<u) (x : ℕ) :
    old (S c) (S u) (S x)=S (old c u x) := S_old cu (Nat.zero_le 1) x

theorem S_width (n c u : ℕ) (cu : c<u) :
    S n + (S u-S c) = S (n+(u-c)) := by unfold S;omega

def Good (r n : ℕ) (D : Scores) :=
  Priority.Small r n D ∧
  (∀ ⦃i⦄, i<r → Price.Valid (D i) n) ∧
  ∀ ⦃i j x y⦄, i<j → j≤r → x<y → y<n → 0<D j x y → D i x y=x+1

theorem good (r n : ℕ) : Good r n Scores.initial :=
  ⟨fun _ _ _ _ _ _ => le_rfl,fun _ h => (Prices.full_valid r n).layer h,fun _ _ _ _ _ _ _ _ _ => rfl⟩

theorem Good.down (g : Good r n D) (ij : i<j) (jr : j≤r) (xy : x≤y)
    (yn : y<n) (z : 0<D j x y) : D i x y=x+1 := by
  rcases xy.eq_or_lt with e|e
  · subst x; exact (g.2.1 (ij.trans_le jr)).diag yn
  exact g.2.2 ij jr e yn z

theorem Good.limit (g : Good r n D) (cu : c<u) (un : u<n)
    (kr : k≤r) (pay : p<D k c u) (i : ℕ) :
    min (Prices.cap k p u i) (c+1)≤D i c u := by
  unfold Prices.cap
  split
  · next v => rw [g.2.2 v kr cu un (by omega)];omega
  split
  · next v => subst i;omega
  omega

theorem pos_row (a : 0<row r c u i D x y) : 0<D i x y := by
  unfold row at a;split at a
  · exact lift_pos a
  exact a

theorem Good.next (g : Good r n D) (cu : c<u) (un : u<n) (kr : k≤r)
    (pay : p<D k c u) : Good r (n+(u-c)) (update r D c u k p) := by
  refine ⟨g.1.next cu un kr,?_,?_⟩
  · intro i hi;rw [update,if_pos hi,Prices.copy]
    exact (g.2.1 hi).copy cu un (g.limit cu un kr pay i)
  intro i j x y ij jr xy yn z
  rw [Priority.formula jr kr] at z
  rw [Priority.formula (ij.trans_le jr).le kr]
  by_cases yu : y<u
  · rw [if_pos yu] at z ⊢
    exact g.2.2 ij jr xy (yu.trans un) z
  rw [if_neg yu] at z ⊢
  by_cases xc : x<c
  · rw [if_pos xc] at z ⊢
    exact g.2.2 ij jr (by omega) (by omega) z
  rw [if_neg xc] at z ⊢
  by_cases xu : x<u
  · rw [if_pos xu] at z ⊢
    have s : 0<Prices.cap k p u j := by omega
    have w : i<k := by unfold Prices.cap at s;split_ifs at s <;> omega
    have y0 := pos_row (r:=r) (i:=j) (D:=D) (x:=c) (y:=y-(u-c))
      (show 0<row r c u j D c (y-(u-c)) by omega)
    have a := g.down ij jr (by omega : c≤y-(u-c)) (by omega) y0
    rw [g.2.2 ij jr xu un (by omega),row,if_pos (ij.trans_le jr)]
    simp only [Prices.cap,if_pos w,a,Price.liftPrice_succ,Price.old_cut cu]
    omega
  rw [if_neg xu] at z ⊢
  have w := pos_row z
  rw [row,if_pos (ij.trans_le jr)]
  simp only [g.2.2 ij jr (show x-(u-c)<y-(u-c) by omega) (by omega) w,Price.liftPrice_succ]
  unfold old;split <;> omega

theorem Good.trim (g : Good r n D) (l : m≤n) : Good r m D :=
  ⟨fun _ _ _ i h p => g.1 i h (p.trans_le l),
   fun _ h => ⟨fun x => (g.2.1 h).diag (x.trans_le l),
    fun a x => (g.2.1 h).bound a (x.trans_le l),
    fun a b x => (g.2.1 h).same a b (x.trans_le l)⟩,
   fun _ _ _ _ i j a x => g.2.2 i j a (x.trans_le l)⟩

/-- The pin is read at zero. All other charged points are at full
ancestors, or immediately after such a point. -/
def Near (r : ℕ) (D : Scores) (k p c : ℕ) :=
  k=r ∨ p=0 ∨ ∃ a t, a≤c ∧ D k a c=a+1 ∧ t≤1 ∧ p=a+t

structure Follows (n : ℕ) (M P : Price) : Prop where
  pin : ∀ {x}, x<n → 0<P 0 (S x)
  pos : ∀ {x y}, x≤y → y<n → 0<M x y → 0<P (S x) (S y)
  pair : ∀ {x y t}, x≤y → y<n → M x y=x+1 → t≤1 → S x+t≤S y →
      S x+t<P (S x+t) (S y)
  read : ∀ {a x y t}, a≤x → x≤y → y<n → M a x=a+1 → t≤1 → a+t<M x y →
      S a+t<P (S x) (S y)

structure Track (r n : ℕ) (D E : Scores) : Prop where
  src : Good r n D
  tgt : Good r (S n) E
  bands : ∀ {i}, i<r → Follows n (D i) (E i)
  last : ∀ {x y}, x≤y → y<n → D r x y ≤ E r (S x) (S y)

theorem initial (r n : ℕ) : Track r n Scores.initial Scores.initial := by
  refine ⟨good _ _,good _ _,fun _ => ⟨?_,?_,?_,?_⟩,?_⟩ <;>
    simp only [Scores.initial,S] <;> intros <;> omega

#print axioms Good.next
#print axioms initial
end OneY.PairPTO.Window.Relax.Neighbour
