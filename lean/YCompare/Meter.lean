import YCompare.Iso
import GapBridge.TwoExact

/-! A bounded ordinal assignment for one-layer tables with no positive
row available for payment. Every weight bounds the exponential of the
sum of the weights of its strict descendants. One copy inserts terms
absorbed by the weight at the relocated cut. -/
namespace YCompare.Meter
open OneY.PairPTO Ordinal
open scoped Ordinal
noncomputable section
abbrev Weight := ℕ → Ordinal.{0}
def total (w : Weight) : ℕ → Ordinal.{0}
  | 0 => 0
  | n+1 => total w n + w n

variable {v w : Weight} {m n c u x y : ℕ} {a : Ordinal.{0}} {D : Scores}

theorem congr_total (h : ∀ i, i<n → v i=w i) : total v n=total w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih (fun i l => h i (by omega)),h _ (by omega)]

theorem increasing (w : Weight) : Monotone (total w) :=
  monotone_nat_of_le_succ fun i => by rw [total];exact le_self_add

theorem lower (w : Weight) (l : x<n) : w x ≤ total w n := by
  apply le_trans _ (increasing w l)
  rw [total];exact le_add_self

theorem strict (w : Weight) (l : m<n) (pos : 0 < w m) :
    total w m < total w n := by
  apply lt_of_lt_of_le _ (increasing w l)
  rw [total];exact lt_add_of_pos_right _ pos

theorem add_closed (p : IsPrincipal (· + ·) a) (z : 0<a) (small : ∀ i, i<n → w i<a) :
    total w n<a := by
  induction n with
  | zero => exact z
  | succ n ih => exact p (ih (fun i l => small i (by omega))) (small _ (Nat.lt_succ_self _))

theorem absorb (cu : c<u) (un : u<n)
    (pre : ∀ i, i < c → v i=w i)
    (post : ∀ i, c ≤ i → i<n → v (i+(u-c))=w i)
    (lost : ∀ i, c ≤ i → i<u → v i+w c=w c) :
    total v (n+(u-c)) = total w n := by
  have first := congr_total pre
  have vanish (i : ℕ) (l : c ≤ i) (h : i≤u) : total v i+w c=total w c+w c := by
    induction l with
    | refl => rw [first]
    | @step i _ ih => rw [total,add_assoc,lost _ (by omega) (by omega),ih (by omega)]
  have endAt (i : ℕ) (l : c+1 ≤ i) (h : i≤n) : total v (i+(u-c))=total w i := by
    induction l with
    | refl =>
      rw [show c+1+(u-c)=u+1 by omega,total,total]
      have e := post c le_rfl (by omega)
      rw [Nat.add_sub_of_le cu.le] at e
      rw [e,vanish u cu.le le_rfl]
    | @step i hi ih =>
      have l : c ≤ i := Nat.le_trans (Nat.le_succ c) hi
      rw [show i+1+(u-c)=i+(u-c)+1 by omega,total,total,post i l (by omega),ih (by omega)]
  exact endAt n (by omega) le_rfl

def charge (D : Scores) (w : Weight) (x : ℕ) : Weight :=
  fun z => if x<z ∧ 0<D 0 x z then w z else 0

def Tower : ℕ → Ordinal.{0}
  | 0 => 0
  | n+1 => ω ^ Tower n

theorem tower_mono : StrictMono Tower := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => change 0<ω^(0:Ordinal.{0});simp
  | succ n ih => exact (isNormal_opow one_lt_omega0).strictMono ih

theorem tower_small (n : ℕ) : Tower n < epsilonAbove 0 := by
  induction n with
  | zero => exact epsilonAbove_lt _
  | succ n ih =>
    exact ((isNormal_opow one_lt_omega0).strictMono ih).trans_eq (epsilonAbove_fixed _)

def initial (n : ℕ) : Weight := fun x => Tower (2*(n-x))

def Safe (D : Scores) (n : ℕ) (w : Weight) : Prop :=
  ∀ x, x<n → ω ^ total (charge D w x) n ≤ w x

theorem initial_safe (D : Scores) (n : ℕ) : Safe D n (initial n) := by
  intro x l
  let e := 2*(n-x-1)
  have h : total (charge D (initial n) x) n < Tower (e+1) := by
    apply add_closed (isPrincipal_add_omega0_opow (Tower e)) (opow_pos _ omega0_pos)
    intro i m
    rw [charge]
    split
    · next b =>
      change Tower (2*(n-i)) < Tower (e+1)
      exact tower_mono (by unfold e;omega)
    exact opow_pos _ omega0_pos
  have a : 2*(n-x)=e+1+1 := by unfold e;omega
  rw [initial,a,Tower]
  exact opow_le_opow_right omega0_pos h.le

theorem initial_small (n : ℕ) : total (initial n) n < epsilonAbove 0 := by
  have h := isPrincipal_add_omega0_opow (epsilonAbove 0)
  rw [epsilonAbove_fixed] at h
  exact add_closed h (epsilonAbove_lt _) (fun _ _ => tower_small _)

theorem Safe.pos (s : Safe D n w) (l : x<n) : 0 < w x :=
  (opow_pos _ omega0_pos).trans_le (s x l)

theorem Safe.trim (s : Safe D n w) (l : m≤n) : Safe D m w :=
  fun _ h => (opow_le_opow_right omega0_pos (increasing _ l)).trans (s _ (h.trans_le l))

#print axioms initial_safe
#print axioms absorb
end
end YCompare.Meter
