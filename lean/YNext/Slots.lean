import YNext.Width
import IBLPShift.TopWidth

/-! Address arithmetic for inserting one consecutive stripe. The same
piecewise translation also describes how an upper-layer arrow skips the
unused suffix in a lower stripe. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {X Y : Diagram} {k : Block} {r : Line} {f g F G : ℕ → ℕ}
variable {a b c d e h i j l m n p q t u v x y z : ℕ}


def liftAt (a d i : ℕ) := if i<a then i else i+d
def more (a d i : ℕ) := if i+1=a then d else 0
def insert (a d : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  if i<a then f i else if i<a+d then f (a-1)+(i+1-a) else f (i-d)

theorem lift_low (h : i<a) : liftAt a d i=i := if_pos h
theorem lift_high (h : a≤ i) : liftAt a d i=i+d := if_neg h.not_gt

@[simp] theorem lift_nil (a i : ℕ) : liftAt a 0 i=i := by simp [liftAt]
@[simp] theorem more_nil (a i : ℕ) : more a 0 i=0 := by simp [more]
@[simp] theorem insert_nil (a i : ℕ) (f) : insert a 0 f i=f i := by
  simp [insert];omega

theorem lift_step (a d i : ℕ) : liftAt a d (i+1) = liftAt a d i + more a d i + 1 := by
  unfold liftAt more
  split_ifs <;> omega

theorem lift_strict (h : i<j) : liftAt a d i < liftAt a d j := by
  unfold liftAt;split_ifs <;> omega

theorem lift_le (h : i≤j) : liftAt a d i ≤ liftAt a d j :=
  h.eq_or_lt.elim (fun u => u ▸ le_rfl) (fun l => (lift_strict l).le)

theorem insert_value (p : 0<a) (l : j≤more a d i) :
    insert a d f (liftAt a d i+j) = f i+j := by
  rcases Nat.eq_zero_or_pos j with rfl|pos
  · rw [Nat.add_zero,Nat.add_zero]
    rcases lt_or_ge i a with z|z
    · rw [lift_low z,insert,if_pos z]
    rw [lift_high z,insert,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]
  unfold more at l
  have h : i+1=a := by split at l <;> omega
  rw [if_pos h] at l
  rw [lift_low (by omega),insert,if_neg (by omega),if_pos (by omega),
      show a-1=i by omega,show i+j+1-a=j by omega]

theorem insert_base (p : 0<a) (f : ℕ → ℕ) (i d : ℕ) :
    insert a d f (liftAt a d i) = f i := insert_value p (Nat.zero_le _)

theorem locate (p : 0<a) (lt : t<liftAt a d l) :
    ∃ i j, i<l ∧ j≤more a d i ∧ t=liftAt a d i+j := by
  induction l with
  | zero => rw [lift_low p] at lt;omega
  | succ l ih =>
    rw [lift_step] at lt
    rcases lt_or_ge t (liftAt a d l) with t|t'
    · obtain ⟨i,j,r,s,u⟩ := ih t
      exact ⟨i,j,by omega,s,u⟩
    exact ⟨l,t-liftAt a d l,Nat.lt_succ_self _,by omega,by omega⟩

theorem locate_last (p : 0<a) (lt : t<liftAt a d l+n) :
    (∃ i j, i<l ∧ j≤more a d i ∧ t=liftAt a d i+j) ∨
    (∃ j, j<n ∧ t=liftAt a d l+j) := by
  rcases lt_or_ge t (liftAt a d l) with h|h
  · exact .inl (locate p h)
  exact .inr ⟨_,by show t-liftAt a d l<n;omega,by omega⟩

/-- B t is the physical position immediately following the final
alpha of a lower band of height t. B 0 is the blue point. -/
def B (t : ℕ) := 2*t+2
def A (t : ℕ) := B t+1
def H (m : ℕ) := B m+2
def skip (m n : ℕ) := liftAt (B m) (2*(n-m))

theorem B_pos (m : ℕ) : 0<B m := by unfold B;omega
theorem B_strict (l : m<n) : B m<B n := by unfold B;omega
theorem B_le (l : m≤n) : B m≤B n := by unfold B;omega
theorem B_step (m) : B (m+1)=A m+1 := by unfold A B;omega
theorem A_next (m) : A (m+1)=B (m+1)+1 := rfl
theorem skip_before (l : i<B m) : skip m n i=i := lift_low l
theorem skip_top (l : m≤n) (t : ℕ) : skip m n (H m+t)=H n+t := by
  rw [skip,lift_high (by unfold H;omega)]
  unfold H B;omega
theorem skip_end (l : m≤n) (t : ℕ) : skip m n (B m+t)=B n+t := by
  rw [skip,lift_high (by omega)];unfold B;omega
theorem skip_comp (a : m≤n) (b : n≤p) (t : ℕ) :
    skip n p (skip m n t)=skip m p t := by
  unfold skip liftAt B;split_ifs <;> omega

/-- Compatibility needed at an upper-layer edge x→y with old heights
m<n. If the source grows, its target grows by the same increment. If
only the target grows, the cut must be strictly above the source. -/
structure Together (m n t d e : ℕ) : Prop where
  lt : m<n
  together : 0<d → t≤m ∧ e=d
  alone : 0<e → d=0 → m<t ∧ t≤n

theorem Together.comm (h : Together m n t d e) (i : ℕ) :
    liftAt (B t) (2*e) (skip m n i) =
      skip (m+d) (n+e) (liftAt (B t) (2*d) i) := by
  rcases h with ⟨a,b,c⟩
  have f : (d=0 ∧ e=0) ∨ (t≤m ∧ e=d) ∨ (d=0 ∧ m<t ∧ t≤n) := by
    rcases Nat.eq_zero_or_pos d with hd|hd
    · exact (Nat.eq_zero_or_pos e).elim (fun he => .inl ⟨hd,he⟩) (fun he => .inr (.inr ⟨hd,c he hd⟩))
    exact .inr (.inl (b hd))
  unfold skip liftAt B;split_ifs <;> omega

theorem Together.space (h : Together m n t d e) (l : j≤more (B t) (2*d) i) :
    skip (m+d) (n+e) (liftAt (B t) (2*d) i+j) =
      liftAt (B t) (2*e) (skip m n i)+j ∧ j≤more (B t) (2*e) (skip m n i) := by
  rcases Nat.eq_zero_or_pos j with rfl|q
  · simp only [Nat.add_zero,h.comm,Nat.zero_le,and_self]
  rcases h with ⟨a,b,c⟩
  unfold more at l
  have f : i+1=B t := by split at l <;> omega
  rw [if_pos f] at l
  obtain ⟨le,rfl⟩ := b (by omega)
  have y : skip m n i=i := skip_before (by have:=B_le le;omega)
  rw [y]
  constructor
  · rw [lift_low (by omega),skip_before (by unfold B at *;omega)]
  exact l.trans (by rw [more,if_pos f])

end YNext.Band
