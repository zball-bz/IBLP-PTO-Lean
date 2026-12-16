import Carry.Flex

/-! Cards 0 through n. The first card precedes the first column.
length B slots (plus one reserve) are followed by a logical point.
In stage j the cards numbered below j have grown by d cells. -/
namespace OneY.PairPTO.Window.Relax.Clock
open Price (old)
open Budget (Track S tile)
variable {B b d n c u x y a p l q j t g : ℕ}

def edge (B b d j x : ℕ) := topAt B b x + d * min j (x+1)
def col (B d j : ℕ) := edge B (B+1) d j
def site (B d j g : ℕ) := (B+2)*g + d*min j g + 1
def base (B j : ℕ) := (B+2)*j+1

theorem start (B b d : ℕ) :
    edge B b d 0 = topAt B b := by funext x;simp [edge]

theorem startC (B d : ℕ) : col B d 0=S B := by rw [col,start];rfl

theorem endAt (B b d : ℕ) (xj : x<j) :
    edge B b d j x=topAt (B+d) (b+d) x := by
  rw [edge,Nat.min_eq_right xj,Nat.mul_succ]
  unfold topAt
  rw [show B+d+2=B+2+d by omega,Nat.add_mul (B+2) d];omega

theorem endC (B d : ℕ) (xj : x<j) :
    col B d j x=S (B+d) x := by
  rw [col,endAt B _ d xj,show B+1+d=B+d+1 by omega]
  rfl

theorem early (g : ℕ) (gj : g<j) (B d : ℕ) : site B d j g=base (B+d) g := by
  rw [site,Nat.min_eq_right gj.le,base,show B+d+2=B+2+d by omega,Nat.add_mul (B+2) d]

theorem late (B d : ℕ) (gj : j≤g) : site B d j g=base B g+d*j := by
  rw [site,Nat.min_eq_left gj,base];omega

theorem onSite (B d j : ℕ) : site B d j j=(B+d+2)*j+1 := by
  rw [site,min_self,show B+d+2=B+2+d by omega,Nat.add_mul (B+2) d]

theorem belowSite (g : ℕ) (gj : g<j) (le : b≤B+1) (d : ℕ) :
    edge B b d j g < site B d j j := by
  rw [endAt B b d gj,onSite,topAt]
  have z := Nat.mul_le_mul_left (B+d+2) (show g+1≤j from gj)
  rw [Nat.mul_succ] at z;omega

theorem aboveSite (B b d : ℕ) (jg : j≤g) :
    site B d j j+b≤edge B b d j g+1 := by
  rw [edge,Nat.min_eq_left (by omega : j≤g+1),topAt,late _ _ (le_refl j),base]
  have := Nat.mul_le_mul_left (B+2) jg
  omega

theorem length (d : ℕ) (ub : u<B) (jn : j≤n) :
    site B d j j+u<col B d j n := by
  have := aboveSite B (B+1) d jn
  unfold col;omega

theorem clear (d : ℕ) (ub : u<B) (n c : ℕ) :
    Clear (col B d j) n (site B d j j+c) (site B d j j+u) := by
  intro x _
  rcases Nat.lt_or_ge x j with e|e
  · exact Or.inl ((belowSite x e le_rfl d).trans_le (Nat.le_add_right _ _))
  exact Or.inr (length d ub e)

theorem addresser (cu : c<u) (ub : u<b) (bound : b≤B+1) (j : ℕ) :
    old (site B (u-c) j j+c) (site B (u-c) j j+u) ∘ edge B b (u-c) j =
      edge B b (u-c) (j+1) := by
  funext x
  rw [Function.comp_apply]
  rcases Nat.lt_or_ge x j with xj|jx
  · have m := belowSite x xj bound (u-c)
    rw [Price.old_of_lt (by omega : edge B b (u-c) j x < site B (u-c) j j+c),
      endAt B b _ xj,endAt B b _ (show x<j+1 by omega)]
  have v := aboveSite B b (u-c) jx
  rw [Price.old_of_ge (by omega : site B (u-c) j j+c ≤ edge B b (u-c) j x),
    edge,edge,Nat.min_eq_left (show j≤x+1 by omega),
    Nat.min_eq_left (show j+1≤x+1 by omega),Nat.mul_succ]
  omega

theorem key (j : ℕ) (cu : c<u) (ub : u<B) :
    old (site B (u-c) j j+c) (site B (u-c) j j+u) ∘ col B (u-c) j =
       col B (u-c) (j+1) :=
  addresser cu (by omega) le_rfl j

theorem stay (j : ℕ) (cu : c<u) (ub : u<B) (l : g≠j)
    (tx : t < (if g<j then B+(u-c) else B)) :
    old (site B (u-c) j j+c) (site B (u-c) j j+u) (site B (u-c) j g+t) =
       site B (u-c) (j+1) g+t := by
  rcases Nat.lt_or_gt_of_ne l with gj|jg
  · rw [if_pos gj] at tx
    rw [early g gj,early g (by omega : g<j+1),onSite,base]
    have b := Nat.mul_le_mul_left (B+(u-c)+2) (show g+1≤j from gj)
    rw [Nat.mul_succ] at b
    unfold old;split <;> omega
  rw [late _ _ jg.le,late _ _ (show j+1≤g from jg),late _ _ le_rfl,base,base,Nat.mul_succ]
  have b := Nat.mul_le_mul_left (B+2) (show j+1≤g from jg)
  rw [Nat.mul_succ] at b
  unfold old;split <;> omega

theorem constant (B d j : ℕ) : site B d (j+1) j=site B d j j := by
  simp [site]

#print axioms addresser
#print axioms stay
end OneY.PairPTO.Window.Relax.Clock
