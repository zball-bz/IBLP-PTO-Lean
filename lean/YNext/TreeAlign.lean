import YNext.TreeCredit

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}

open Row (bump)

structure Select (F : Frame) (c : ℕ) (s r : Row) : Prop where
  leaf : In F c r
  le : r≤s
  maximal : Blocked (F.leaves c) r s

theorem Select.unique (p : Select F c s r) (q : Select F c s t) : r=t :=
  le_antisymm (le_of_not_gt (fun h => p.le.not_gt (q.maximal _ p.leaf h)))
    (le_of_not_gt (fun h => q.le.not_gt (p.maximal _ q.leaf h)))

theorem Select.fixed (p : Select F c s r) (v : In F c s) : s=r :=
  le_antisymm (p.maximal.le v) p.le

theorem Select.after (p : Select F c s r) (q : In F c t) (h : s<t) :
    ∀ d, Adj F c r d → bump r d≤t := fun _ e => e.stop q (p.le.trans_lt h)

/-- The alignment is the actual left-to-right scan, with no
unrecorded insertions in other columns. During the scan the input
on the target side is always taken from the original board. -/
inductive Forward (F : Frame) (K c u : ℕ) : Frame→Row→Prop where
  | begin : Forward F K c u F 1
  | pass {G : Frame} {a : Row} {j : ℕ} :
      Forward F K c u G a → Adj F u a j → In G c (bump a j) →
      Forward F K c u G (bump a j)
  | add {G : Frame} {a : Row} {j : ℕ} :
      Forward F K c u G a → Adj F u a j → ¬In G c (bump a j) →
      Push G K c a j → Forward F K c u (extend G c a j) (bump a j)

structure Align (F H : Frame) (K c u : ℕ) (b a : Row) where
  orig : Strict F K
  edge : F.arrow b c u
  edit : Edits K c F H
  here : In F u a
  bound : a≤b
  data : ∀ t, In H c t ↔ In F c t ∨ In F u t ∧ t≤a
  rows : ∀ t, In H c t → ∃ r, Select F c t r ∧ ∀ y, H.arrow t c y ↔ F.arrow r c y
  paid : Credit H c (F.leaves u) a
  script : Forward F K c u H a

namespace Align

def begin (p : Strict F K) (v : F.arrow b c u) : Align F F K c u b 1 where
  orig := p
  edge := v
  edit := .refl p.toSound
  here := p.first (p.shape v).2.1
  bound := p.positive (p.shape v).2.1 (p.shape v).2.2.2
  data t := by
    refine ⟨fun h => .inl h,?_⟩
    rintro (h|⟨u',h⟩)
    · exact h
    rw [le_antisymm h (p.positive (p.shape v).2.1 u')]
    exact p.first ((p.shape v).1.trans (p.shape v).2.1)
  rows t h := ⟨t,⟨h,le_rfl,.prior le_rfl⟩,fun _ => Iff.rfl⟩
  paid := p.credit _ _ _
  script := .begin

variable (p₀ : Align F H K c u b a)
include p₀

theorem old : c<F.width := (p₀.orig.shape p₀.edge).1.trans (p₀.orig.shape p₀.edge).2.1
theorem new : c<H.width := p₀.edit.width ▸ p₀.old

theorem kept (v : In F c t) : In H c t := (p₀.data _).mpr (.inl v)

theorem past (m : In F c t) : H.arrow t c y ↔ F.arrow t c y := by
  obtain ⟨_,e,h⟩ := p₀.rows t (p₀.kept m)
  exact (e.fixed m).symm ▸ h _

theorem carries (w : In H c t) (v : t≤b) : In F u t := by
  rcases (p₀.data _).mp w with e|e
  · exact (p₀.orig.shape (p₀.orig.lower p₀.edge e v)).2.2.2
  exact e.1

theorem present : In H c a := (p₀.data _).mpr (.inr ⟨p₀.here,le_rfl⟩)

theorem transfer (l : a<b) : ∃ j, Adj F u a j ∧ bump a j≤b ∧ In F u (bump a j) := by
  have e := (p₀.orig.shape p₀.edge).2
  obtain ⟨j,_,t⟩ := p₀.orig.follow e.1 p₀.here
  have w := t.stop e.2.2 l
  exact ⟨j,t,w,t.next.resolve_right (ne_of_lt (w.trans_lt (p₀.orig.bounded e.1 e.2.2)))⟩

theorem quiet (e : Adj F u a j) (l : bump a j≤b) (w : In H c s) (v : a<s) :
    bump a j≤s := by
  rcases le_or_gt s b with t|t
  · exact e.stop (p₀.carries w t) v
  exact l.trans t.le

theorem available (e : Adj F u a j) (l : bump a j≤b)
    (q : ¬In H c (bump a j)) : Push H K c a j := by
  obtain ⟨i,_,t⟩ := p₀.edit.carry.target.follow p₀.new p₀.present
  have g : bump a j<bump a i := by
    rcases t.next with h|h
    · exact lt_of_le_of_ne (p₀.quiet e l h (Row.lt_bump _ _)) (fun a => q (a.symm ▸ h))
    exact (l.trans_lt (p₀.edit.carry.target.bounded p₀.new
      (p₀.kept (p₀.orig.shape p₀.edge).2.2.1))).trans_eq h.symm
  have w := (Row.bump_strictMono_exponent a).lt_iff_lt.mp g
  exact ⟨p₀.edit.carry.target,p₀.new,t.toTail.lower w,
    (Row.bump_mono_exponent a w).trans (t.bound p₀.edit.carry.target.toOrdered p₀.new)⟩

end Align
#print axioms Align.available
end
end YNext.TreeBook
