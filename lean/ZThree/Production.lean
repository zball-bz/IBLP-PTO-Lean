import ZThree.Views

/-!
At each successor, requests are interpreted as subsets of the
preceding domain. A duplicate extension is represented once, at
the first request in the intrinsic order. A new name records both
its birth stage and the chosen request. All tests below are low.
-/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
open Function
variable {M : Model} {B : Alphabet M} {S T : View M}
    {X : Type} {Γ : Ctx M X} {A C : X → View M}
    {i j x y z b : M.R} {q : X → M.R}

structure Ready (B : Alphabet M) (S T : View M) : Prop where
  support : ∀ x, T.has x → B.C x
  bound : ∀ x y, T.mem x y → S.has x ∧ T.has y
  linear : Linear M T.has T.lt
  wf : InternalWF M T.has T.lt

structure Instruction (B : Alphabet M) where
  run : View M → View M
  low : ∀ {X : Type} {Γ : Ctx M X} {S : X → View M},
    View.Visible Γ S → View.Visible Γ (run ∘ S)
  correct : ∀ {S}, View.Defined S → View.Good B S → Ready B S (run S)

theorem Instruction.defined (o : Instruction B) (h : View.Defined S) : View.Defined (o.run S) :=
  (o.low (h.const (null M Unit))).atIndex ()

namespace Production

def EqualRow (S T : View M) (a b : M.R) := ∀ x, S.mem x a ↔ T.mem x b

def Fresh (S T : View M) (b : M.R) :=
  T.has b ∧ (∀ a, S.has a → ¬ EqualRow S T a b) ∧
    ∀ a, T.has a → T.lt a b → ¬EqualRow T T a b

def Tag (B : Alphabet M) (S T : View M) (i x b : M.R) :=
  B.pair i b = x ∧ Fresh S T b

def Added (B : Alphabet M) (S T : View M) (i : M.R) : View M where
  has x := ∃ b, Tag B S T i x b
  mem x y := ∃ b, Tag B S T i y b ∧ T.mem x b
  lt x y := ∃ b, Tag B S T i y b ∧
    (S.has x ∨ ∃ a, Tag B S T i x a ∧ T.lt a b)

theorem equal_def (a : View.Visible Γ A) (c : View.Visible Γ C)
    {u v : X → M.R} (h : Term Γ.real u) (l : Term Γ.real v) :
    Simple Γ (fun w => EqualRow (A w) (C w) (u w) (v w)) := by
  unfold EqualRow
  refine allR ?_
  intro Y Δ π m x p
  exact (a.mem.test m p (m.real h)).iff (c.mem.test m p (m.real l))

theorem fresh_def (a : View.Visible Γ A) (c : View.Visible Γ C) (h : Term Γ.real q) :
    Simple Γ (fun w => Fresh (A w) (C w) (q w)) := by
  refine (c.has.eval h).and (Simple.and (allR ?_) (allR ?_))
  · intro Y Δ π m x t
    exact (a.has.test m t).imp (equal_def (a.comp m) (c.comp m) t (m.real h)).neg
  intro Y Δ π m x t
  exact (c.has.test m t).imp ((c.lt.test m t (m.real h)).imp
    (equal_def (c.comp m) (c.comp m) t (m.real h)).neg)

theorem tag_def (B : Alphabet M) (a : View.Visible Γ A) (c : View.Visible Γ C)
    {u v z : X → M.R} (h : Term Γ.real u) (l : Term Γ.real v) (p : Term Γ.real z) :
    Simple Γ (fun w => Tag B (A w) (C w) (u w) (v w) (z w)) :=
  (B.pair_def h p l).and (fresh_def a c p)

theorem added_def (B : Alphabet M) (a : View.Visible Γ A) (c : View.Visible Γ C)
    (h : Term Γ.real q) :
    View.Visible Γ (fun w => Added B (A w) (C w) (q w)) := by
  constructor
  · constructor
    intro Y Δ π m x t
    refine exR ?_
    intro Z Θ ρ n y v
    let r := m.trans n
    exact tag_def B (a.comp r) (c.comp r) (r.real h) (n.real t) v
  · constructor
    intro Y Δ π m x y t u
    refine exR ?_
    intro Z Θ ρ n b v
    let r := m.trans n
    exact (tag_def B (a.comp r) (c.comp r) (r.real h) (n.real u) v).and
      (c.mem.test r (n.real t) v)
  constructor
  intro Y Δ π m x y t u
  refine exR ?_
  intro Z Θ ρ n b v
  let r := m.trans n
  refine (tag_def B (a.comp r) (c.comp r) (r.real h) (n.real u) v).and
    ((a.has.test r (n.real t)).or (exR ?_))
  intro U Ξ σ s l k
  let d := r.trans s
  exact (tag_def B (a.comp d) (c.comp d) (d.real h) ((n.trans s).real t) k).and
    (c.lt.test d k (s.real v))

theorem added_fixed (B : Alphabet M) (s : View.Defined S) (t : View.Defined T) (i : M.R) :
    View.Defined (Added B S T i) :=
  (added_def B (s.const (null M Unit)) (t.const _) (Term.const i)).atIndex ()

theorem tag_unique (a : Tag B S T i x y) (b : Tag B S T j x z) : i=j ∧ y=z :=
  B.pair_eq (a.1.trans b.1.symm)

theorem tag_mem (l : Tag B S T i y b) :
    (Added B S T i).mem x y ↔ T.mem x b := by
  refine ⟨?_,fun h => ⟨_,l,h⟩⟩
  rintro ⟨_,h,k⟩
  exact (tag_unique h l).2 ▸ k

theorem tag_order (l : Tag B S T i y b) :
    (Added B S T i).lt x y ↔ S.has x ∨ ∃ a, Tag B S T i x a ∧ T.lt a b := by
  refine ⟨?_,fun h => ⟨_,l,h⟩⟩
  rintro ⟨_,h,k⟩
  exact (tag_unique h l).2 ▸ k

theorem fresh_unique (h : Ready B S T) {a b : M.R} (p : Fresh S T a)
    (q : Fresh S T b) (e : EqualRow T T a b) : a=b := by
  rcases h.linear.tri _ _ p.1 q.1 with l|l|l
  · exact (q.2.2 a p.1 l e).elim
  · exact l
  exact (p.2.2 b q.1 l (fun x => (e x).symm)).elim

#print axioms fresh_def
#print axioms added_def
#print axioms fresh_unique
end Production
end GapStudy.ThreeSort.Local
