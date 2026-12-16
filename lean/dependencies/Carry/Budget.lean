import Carry.SameWidth

/-!
A fixed bound on the TOTAL number of arbitrary exceptions, over all
rounds of a path. Near payments need no exception. Each logical column
has B+2 actual columns and the left end has B+1 pins.
-/
namespace OneY.PairPTO.Window.Relax.Budget
open Price (old liftPrice)
open Neighbour (Near Good good rect past before splitPoint crossed seam samePrice lift_le)
variable {r B b d n m c u k i x y a p l q j t w : ℕ} {D E : Scores} {M P : Price}

def S (B x : ℕ) := (B+2)*x+(B+1)

theorem below (B x : ℕ) : B<S B x := by unfold S;omega

theorem gap (B : ℕ) (e : x<y) : S B x + (B+1)<S B y := by
  have v := Nat.mul_le_mul_left (B+2) (show x+1≤y from e)
  rw [Nat.mul_add,Nat.mul_one] at v
  unfold S;omega

theorem mono (B : ℕ) : StrictMono (S B) :=
  fun _ _ l => lt_of_le_of_lt (Nat.le_add_right _ _) (gap B l)

theorem SL {x y} : S B x < S B y ↔ x<y := (mono B).lt_iff_lt
theorem SE {x y} : S B x ≤ S B y ↔ x≤y := (mono B).le_iff_le

theorem width (B n : ℕ) (_cu : c<u) :
    S B n + (S B u-S B c) = S B (n+(u-c)) := by
  unfold S
  rw [Nat.mul_add,Nat.mul_sub]
  omega

theorem translate (B : ℕ) (cu : c<u) (x : ℕ) (_m : c≤x) :
    S B x - (S B u-S B c) = S B (x-(u-c)) ∨ x<u := by
  by_cases a : x<u
  · exact .inr a
  have q := width B (x-(u-c)) cu
  rw [show x-(u-c)+(u-c)=x by omega] at q
  exact .inl (by omega)

theorem move_S (cu : c<u) (t1 : t≤B+1) (x : ℕ) :
    old (S B c) (S B u) (S B x+t)= S B (old c u x)+t := by
  by_cases a : x<c
  · have b := gap B a
    rw [Price.old_of_lt (by omega : S B x+t<S B c),Price.old_of_lt a]
  have b := (SE (B:=B)).mpr (show c≤x by omega)
  rw [Price.old_of_ge (by omega : S B c≤S B x+t),Price.old_of_ge (by omega : c≤x),
    ←width B x cu];omega

theorem SP (B : ℕ) (cu : c<u) (x : ℕ) :
    old (S B c) (S B u) (S B x)=S B (old c u x) := move_S cu (Nat.zero_le (B+1)) x

def tile (b t : ℕ) := if t=0 then 0 else b+1

theorem tile_le (v : b≤B) (t : ℕ) : tile b t≤B+1 := by unfold tile;split <;> omega

theorem tile_mono (v : d≤b) (t : ℕ) : tile d t≤tile b t := by
  unfold tile;split <;> omega

theorem room (s : b≤B) (l : x<y) (t : ℕ) : S B x+tile b t < S B y :=
  lt_of_le_of_lt (Nat.add_le_add_left (tile_le s t) _) (gap B l)

structure Follows (B b n : ℕ) (M P : Price) : Prop where
  pin : ∀ {x j}, x<n → j≤B → j<P j (S B x)
  pos : ∀ {x y}, x≤y → y<n → 0<M x y → b<P (S B x) (S B y)
  pair : ∀ {x y t}, x≤y → y<n → M x y=x+1 → t≤B+1 → S B x+t≤S B y →
      S B x+t<P (S B x+t) (S B y)
  read : ∀ {a x y t}, a≤x → x≤y → y<n → M a x=a+1 → t≤1 → a+t<M x y →
      S B a+tile b t<P (S B x) (S B y)

structure Track (B b r n : ℕ) (D E : Scores) : Prop where
  bal : b≤B
  src : Good r n D
  tgt : Good r (S B n) E
  bands : ∀ {i}, i<r → Follows B b n (D i) (E i)
  last : ∀ {x y}, x≤y → y<n → D r x y ≤ E r (S B x) (S B y)

theorem fits (h : b≤B) (v : a+t≤x) : S B a+tile b t≤S B x := by
  rcases (show a≤x by omega).eq_or_lt with j|j
  · subst x;rw [show t=0 by omega,tile,if_pos rfl];omega
  exact (room h j t).le

theorem full (s : b≤B) (v : ∀ ⦃x y⦄, x≤y → y<n → M x y≤x+1)
    (e : ∀ x y, P x y=x+1) : Follows B b n M P := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x j _ _;rw [e];omega
  · intro x y _ _ _;rw [e];have := below B x;omega
  · intro x y t _ _ _ _ _;rw [e];omega
  intro a x y t _ xy yn _ _ p
  have := v xy yn
  rw [e]
  exact Nat.lt_succ_of_le (fits s (by omega))

#print axioms move_S
#print axioms full
end OneY.PairPTO.Window.Relax.Budget
