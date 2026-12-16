import YNext.TreeLast

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G : Frame} {x y z : Fin F.width} {a b c α β : Row} {d j i K L : ℕ}

theorem Saturates.less (h : Saturates F d a x y) (n : F.Normal)
    (q : Peak F d y b) (s : Stem d a b) : a.coeff d < b.coeff d := by
  have l := q.max _ (h.2.occurs n) (s.symm.trans (stem_bump _ _).symm)
  rw [Row.coeff_bump_at] at l
  exact l

theorem Saturates.common (h : Saturates F d a x z) (k : Saturates F d b y z)
    (n : F.Normal) (s : Stem d a b) (l : x<y) :
    a.coeff d<b.coeff d ∧ Saturates F d a x y := by
  obtain ⟨t,e,v⟩ := k.1.finish n
  have g := k.2.each t e.occurs ((Row.lt_bump t d).trans_eq v)
  have u : Row.bump a (d+1)=Row.bump t (d+1) :=
    Row.bump_eq_of_jump_le (Row.jump_le_iff.mpr fun i k =>
      (s i k).trans (bump_coeff_same v.symm (Nat.le_of_lt k)))
  have p : Saturates F d a x y := by
    refine ⟨h.1,n,h.2.src,h.2.low,fun w r b => (n.common (h.2.each w r b) g l ?_).1⟩
    intro i a j
    have q : w<Row.bump t (d+1) :=
      b.trans_le ((Row.bump_mono_exponent _ (Nat.le_succ d)).trans_eq u)
    exact q.trans_le (le_of_not_gt fun q => j.not_ge (e.2 _ a q))
  exact ⟨p.less n k.1 s,p⟩

theorem Saturates.trans (h : Saturates F d a x y) (k : Saturates F d b y z)
    (n : F.Normal) (s : Stem d a b) : Saturates F d a x z :=
  ⟨h.1,h.2.trans (k.2.descend n (h.2.ready n).2 (s.bump_lt (h.less n k.1 s)))⟩

#print axioms Saturates.common
end
end YNext.TreeBook
