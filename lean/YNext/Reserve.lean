import YNext.Rise

/-! Real, empty and unit ribbon layouts. Before copying arbitrary
powers, give the second column one pair in each moving band. The top
band already has its entire finite capacity. -/
namespace YNext.Tower
open IBLP hiding B
open IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g F G M N S T C D₀ D₁ : Sizes}
variable {i j l m n q t u v x y z b : ℕ}

variable {d h a : ℕ}
namespace Init


def zero : Sizes := fun _ => 0
def one : Sizes := fun _ => 1
def scale (d h m : ℕ) : Sizes := fun i => if i<d then m else h+1
def grow (d m : ℕ) : Sizes := fun i => if i<d then m else 0
def spread (a : ℕ) := weave zero zero one a
def reserve (d h a : ℕ) := 2*d+2*h+6+(d-a)

theorem size_dynamic (l : i≤d) (h m : ℕ) : base (scale d h m) i=i*(2*m+2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [successor,ih (by omega),scale,if_pos (show i<d from l),Nat.succ_mul i,B]

theorem static (d h m : ℕ) : scale d h m d=h+1 := if_neg (lt_irrefl _)
theorem mobile (l : i<d) : scale d h m i=m := if_pos l

theorem origin (l : i≤d) (h : ℕ) : base (scale d h 0) i=2*i := by
  rw [size_dynamic l];omega
theorem unit (l : i≤d) (h : ℕ) : base (scale d h 1) i=4*i := by
  rw [size_dynamic l];omega
theorem ost (d h : ℕ) : tip (scale d h 0) (d+1)+1=reserve d h d := by
  rw [tip_eq,successor,static,origin le_rfl]
  unfold B reserve;omega
theorem full (d h m : ℕ) : tip (scale d h m) (d+1)=d*(2*m+2)+2*h+5 := by
  rw [tip_eq,successor,static,size_dynamic le_rfl]
  unfold B;omega

theorem flow (d h : ℕ) : Flows (scale d h 0) (scale d h 1) (d+1) := by
  intro i _;unfold scale;split <;> omega
theorem pay (d h : ℕ) : crossing (scale d h 0) (scale d h 1) (d+1)=spread d := by
  apply Warp.eq
  intro t
  have z : Agree (scale d h 0) zero d := fun _ u => mobile u
  have q : Agree (fun i => scale d h 1 i-scale d h 0 i) one d :=
    fun i u => by change scale d h 1 i-scale d h 0 i=1;rw [mobile u,mobile u]
  rw [crossing,weave_next,weave_same z z q,static,static,Nat.sub_self,Nat.mul_zero,ite_self,
    Nat.add_zero]
  rfl

theorem crossing_at (l : i≤d) (h : ℕ) :
    crossing (scale d h 0) (scale d h 1) i=spread i := by
  have z : Agree (scale d h 0) zero i := fun _ u => mobile (u.trans_le l)
  exact weave_same z z (fun j u => by
    rw [mobile (u.trans_le l),mobile (u.trans_le l)];rfl)

theorem zero_wide (n : ℕ) : Widen zero one zero one n :=
  ⟨fun _ _ => rfl,fun _ _ _ => Nat.zero_le _⟩
theorem zi (n : ℕ) : base zero n=2*n := by
  induction n with
  | zero => rfl
  | succ i ih => rw [successor,ih,B,zero];omega
theorem ui (n : ℕ) : base one n=4*n := by
  induction n with
  | zero => rfl
  | succ i ih => rw [successor,ih,B,one];omega

@[simp] theorem first_spread (a : ℕ) : spread a 0=0 := (spread a).zero

theorem add (a i : ℕ) :
    spread (a+1) i=spread a i+(if 2*a+2≤ i then 2 else 0) := by
  rw [spread,weave_next,pt,zi];rfl

theorem later (l : 2*a≤ i) : spread a i=i+2*a := by
  have e := (zero_wide a).after (t:=i) (by rw [zi];exact l)
  rw [zi,ui] at e
  rw [spread,e];omega

theorem keep (l : i<2*a+2) : spread (a+1) i=spread a i := by
  rw [add,if_neg l.not_ge,Nat.add_zero]
theorem paid (l : 2*a+2≤ i) : spread (a+1) i=spread a i+2 := by
  rw [add,if_pos l]

theorem blue_spread (a : ℕ) : spread a (2*a+2)=4*a+2 := by rw [later (by omega)];omega
theorem next_spread (a : ℕ) : spread a (2*a+3)=4*a+3 := by rw [later (by omega)];omega

theorem ghost (d h i : ℕ) : reserve d h i≥2*d+6 := by unfold reserve;omega
theorem reduce (l : a<d) : reserve d h (a+1)+1=reserve d h a := by
  unfold reserve;omega

end Init
end YNext.Tower
