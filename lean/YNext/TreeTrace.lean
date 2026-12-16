import YNext.TreeReread

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}

open Row (bump)

/-! A finite list of horizontal insertions whose master columns are
all at least n. Remembering this lower bound gives literal left copies
when the right side of a later splice is saturated. -/
inductive Edits (K n : ℕ) : Frame→Frame→Type where
  | refl {F : Frame} : Sound F K → Edits K n F F
  | step {F : Frame} {c : ℕ} {a : Row} {d : ℕ} : n≤ c → Push F K c a d → Edits K n F (extend F c a d)
  | thenDo {F G H : Frame} : Edits K n F G → Edits K n G H → Edits K n F H

theorem Push.out (p₀ : Push F K c a l) (q : x< c) : ¬Branch F c a x :=
  fun b => b.elim (fun e => q.ne e.symm) fun e => q.not_gt (p₀.base.shape e).1

theorem Push.static (p₀ : Push F K c a l) (q : x< c) :
    (extend F c a l).leaves x=F.leaves x :=
  if_neg (p₀.out q)

theorem Push.frozen (p₀ : Push F K c a l) (q : x< c) :
    (extend F c a l).arrow t x y ↔ F.arrow t x y := by
  rw [arrow]
  constructor
  · rintro (⟨s,e,p⟩|⟨p,e⟩)
    · rw [keep (p₀.out q)] at p
      exact p ▸ e
    exact p.symm ▸ e
  exact fun e => .inl ⟨_,e,keep (p₀.out q)⟩

namespace Edits

def carry {F G : Frame} : Edits K n F G → Carry F G K
  | .refl t => .refl t
  | .step _ t => t.carry
  | .thenDo p q => p.carry.trans q.carry

variable (h : Edits K n F G)

def weaken (q : m≤n) : Edits K m F G := by
  induction h with
  | refl p => exact .refl p
  | step e p => exact .step (q.trans e) p
  | thenDo _ _ x y => exact .thenDo x y

theorem columns (x : ℕ) : h.carry.col x=x := by
  induction h with
  | refl | step => rfl
  | thenDo p q xh yh =>
    change q.carry.col (p.carry.col x)=x
    rw [xh,yh]

include h

theorem width : G.width=F.width := by
  induction h with
  | refl | step => rfl
  | thenDo _ _ e f => exact f.trans e

theorem same (p : x<n) : G.leaves x=F.leaves x := by
  induction h with
  | refl => rfl
  | step l d => exact d.static (p.trans_le l)
  | thenDo _ _ e f => exact f.trans e

theorem earlier (p : x<n) : G.arrow s x y ↔ F.arrow s x y := by
  induction h with
  | refl => rfl
  | step l d => exact d.frozen (p.trans_le l)
  | thenDo _ _ e f => exact f.trans e

theorem reset (p : x<n) (s : Row) : h.carry.row x s=s := by
  induction h with
  | refl => rfl
  | step l d => exact Push.keep (d.out (p.trans_le l))
  | thenDo a b f e =>
    change b.carry.row (a.carry.col x) (a.carry.row x s)=s
    rw [a.columns,f,e]

end Edits

#print axioms Edits.earlier
end
end YNext.TreeBook
