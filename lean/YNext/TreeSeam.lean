import YNext.TreeTarget

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}
open OmegaY.PTO (old old_lt old_ge old_cut old_strict)
open Row (bump)

def paste (F H : Frame) (c u : ℕ) (b : Row) : Frame where
  width := F.width+(u-c)
  limit := F.limit
  leaves x := if x<u then F.leaves x else H.leaves (x-(u-c))
  arrow s x y := if y<u then F.arrow s x y
    else if x< c then H.arrow s x (y-(u-c))
    else if x<u then F.arrow s x u ∧ s<b ∧ (c=y-(u-c) ∨ H.arrow s c (y-(u-c)))
    else H.arrow s (x-(u-c)) (y-(u-c))

namespace Align
variable (P : Align F H K c u b b)
local notation "D" => paste F H c u b
local notation "f" => OmegaY.PTO.old c u
include P

theorem cu : c<u := (P.orig.shape P.edge).1
theorem uw : u<F.width := (P.orig.shape P.edge).2.1

theorem same_leaf (p : s≤b) : In H c s ↔ In F u s :=
  ⟨fun t => P.carries t p,fun t => (P.data _).mpr (.inr ⟨t,p⟩)⟩

theorem at_base (p : s≤b) (q : x< c) : F.arrow s x c ↔ F.arrow s x u := by
  constructor
  · intro h;exact P.orig.toOrdered.span h P.edge p
  exact fun h => (P.orig.common h P.edge q (.prior p)).1

theorem after (p : c≤x) (h : F.arrow s x u) (q : s<b) :
    ∀ t, Blocked (F.leaves x) s t → t<b := by
  intro t a
  rcases p.eq_or_lt with rfl|p
  · exact a _ (P.orig.shape P.edge).2.2.1 q
  by_contra! l
  have z : Blocked (F.leaves x) s b := fun _ g n => l.trans_lt (a _ g n)
  exact q.not_ge (P.orig.toOrdered.clash P.edge h p z).2.2

theorem boundary (p : c≤x) (h : F.arrow s x u) (q : s<b)
    (v : Tail F x s d) : bump s d≤b := by
  exact le_of_not_gt fun y => (P.after p h q b
    (fun _ t h => y.trans_le (v.stop t h))).false

omit P in
theorem left_leaf (h : x<u) : (D).leaves x=F.leaves x := if_pos h

omit P in
theorem left (h : y<u) : (D).arrow s x y ↔ F.arrow s x y := by
  simp [paste,h]

theorem ahead (h : c≤y) : u≤f y := by
  rw [old_ge h];have := P.cu;omega

theorem tail_pos (h : u≤y) : ∃ z, c≤z ∧ y=f z := by
  have := P.cu
  have e : c≤y-(u-c) := by omega
  exact ⟨_,e,by rw [old_ge e];omega⟩

theorem right_leaf (x) : (D).leaves (f x)=H.leaves x := by
  rcases lt_or_ge x c with l|l
  · rw [old_lt l,left_leaf (l.trans P.cu),P.edit.same l]
  have g := P.ahead l
  change (if f x<u then F.leaves (f x) else H.leaves (f x-(u-c)))=H.leaves x
  rw [if_neg g.not_gt,old_ge l,Nat.add_sub_cancel]

omit P in
theorem below (q : x<F.width) : f x<(D).width := by
  change OmegaY.PTO.old c u x<F.width+(u-c)
  unfold OmegaY.PTO.old;split <;> omega

theorem right (x y) : (D).arrow s (f x) (f y) ↔ H.arrow s x y := by
  rcases lt_or_ge y c with l|l
  · rw [old_lt l,left (l.trans P.cu)]
    rcases lt_or_ge x c with h|h
    · rw [old_lt h,P.edit.earlier h]
    exact iff_of_false (fun t => (l.trans_le h).not_ge
      ((show x≤f x by rw [old_ge h];omega).trans (P.orig.shape t).1.le))
      (fun t => (l.trans_le h).not_ge (P.edit.carry.target.shape t).1.le)
  have n := P.ahead l
  rw [old_ge l] at n
  simp only [paste,if_neg n.not_gt,old_ge l,Nat.add_sub_cancel]
  rcases lt_or_ge x c with h|h
  · rw [old_lt h,if_pos h]
  have p := P.ahead h
  have e := P.cu.le.trans p
  rw [if_neg e.not_gt,if_neg p.not_gt,old_ge h,Nat.add_sub_cancel]

theorem cross (l : c≤x) (v : x<u) (w : c≤y) :
    (D).arrow s x (f y) ↔ F.arrow s x u ∧ s<b ∧ (c=y ∨ H.arrow s c y) := by
  have n := P.ahead w
  rw [old_ge w] at n
  simp only [paste,if_neg n.not_gt,if_neg l.not_gt,if_pos v,old_ge w,Nat.add_sub_cancel]

end Align
#print axioms Align.boundary
#print axioms Align.cross
end
end YNext.TreeBook
