import YNext.TreeProtected

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}

open Row (bump)

/-! A right copy can renumber a row without losing any genuinely
old saturated path. Explicit transport through weak intermediate
states makes this property stable under finite composition. -/
structure Carry (F G : Frame) (K : ℕ) where
  source : Sound F K
  target : Sound G K
  col : ℕ→ℕ
  row : ℕ→Row→Row
  strict : StrictMono col
  below : ∀ ⦃x⦄, x<F.width → col x<G.width
  limit : G.limit=F.limit
  leaf : ∀ ⦃x a⦄, x<F.width → In F x a → In G (col x) (row x a)
  shape : ∀ x, StrictMono (row x)
  later : ∀ x a, a≤row x a
  high : ∀ x a i, K≤ i → (row x a).coeff i=a.coeff i
  space : ∀ x a d, bump a d<F.limit → bump (row x a) d<G.limit
  direct : ∀ ⦃x y a⦄, F.arrow a x y → G.arrow (row x a) (col x) (col y)
  aligned : ∀ ⦃x y a⦄, F.arrow a x y → row x a≤row y a
  keep : ∀ ⦃x a d⦄, x<F.width → Saved F x a d → Saved G (col x) (row x a) d
  agree : ∀ ⦃x y a b d⦄, Saved F x a d → F.arrow a x y → a≤b →
    bump b d=bump a d → bump (row y b) d=bump (row x a) d

namespace Carry

def refl (p : Sound F K) : Carry F F K where
  source := p
  target := p
  col := id
  row _ := id
  strict := strictMono_id
  below _ h := h
  limit := rfl
  leaf _ _ _ h := h
  shape _ := strictMono_id
  later _ _ := le_rfl
  high _ _ _ _ := rfl
  space _ _ _ h := h
  direct _ _ _ h := h
  aligned _ _ _ _ := le_rfl
  keep _ _ _ _ h := h
  agree _ _ _ _ _ _ _ _ h := h

def trans (p : Carry F G K) (q : Carry G H K) : Carry F H K where
  source := p.source
  target := q.target
  col := q.col ∘ p.col
  row x := q.row (p.col x) ∘ p.row x
  strict := q.strict.comp p.strict
  below _ t := q.below (p.below t)
  limit := q.limit.trans p.limit
  leaf _ _ t h := q.leaf (p.below t) (p.leaf t h)
  shape x := (q.shape _).comp (p.shape x)
  later _ _ := (p.later _ _).trans (q.later _ _)
  high _ _ _ l := (q.high _ _ _ l).trans (p.high _ _ _ l)
  space _ _ _ h := q.space _ _ _ (p.space _ _ _ h)
  direct _ _ _ t := q.direct (p.direct t)
  aligned _ _ _ t := (q.aligned (p.direct t)).trans ((q.shape _).monotone (p.aligned t))
  keep _ _ _ t h := q.keep (p.below t) (p.keep t h)
  agree _ _ _ _ _ w t g v :=
    q.agree (p.keep ((p.source.shape t).1.trans (p.source.shape t).2.1) w) (p.direct t)
      ((p.aligned t).trans ((p.shape _).monotone g)) (p.agree w t g v)

end Carry

theorem Push.shared_order (h : Push F K c a l) (e : F.arrow s x y) :
    move F c a l x s≤move F c a l y s := by
  by_cases w : s=a
  · subst s
    by_cases b : Branch F c a x
    · rw [act b,act (h.sends b e le_rfl)]
    rw [keep b];exact weak _ _ _ _ _ _
  exact (h.parallel e w).le

def Push.carry (h : Push F K c a l) : Carry F (extend F c a l) K where
  source := h.base
  target := h.sound
  col := id
  row := move F c a l
  strict := strictMono_id
  below _ t := t
  limit := rfl
  leaf _ _ _ t := mapped t
  shape := mono F c a l
  later := weak F c a l
  high := by
    intro x s i p
    unfold move;split
    · exact skip_coeff _ _ _ (h.height.trans_le p)
    rfl
  space := by
    intro x s d t
    rcases lt_or_ge s a with q|q
    · rw [before q];exact t
    rw [←new_bump q]
    exact (mono _ _ _ _ _ t).trans_eq (unchanged h.cap)
  direct _ _ _ e := longer e
  aligned _ _ _ e := h.shared_order e
  keep _ _ _ _ t := h.protect t
  agree _ _ _ _ _ q e w v := h.shared q e w v

#print axioms Carry.trans
#print axioms Push.carry
end
end YNext.TreeBook
