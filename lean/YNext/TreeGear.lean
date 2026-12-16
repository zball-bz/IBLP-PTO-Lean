import YNext.TreeRoom
import YNext.TicketStart

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}
open OmegaY.PTO (old old_lt old_ge old_cut old_strict)
open Row (bump)
variable {S T : ℕ}

/-! The last leaf of the bottom band is a movable lower priority
for a semantic column. Auxiliary bands can use the full key arity,
which avoids a separate type of one-dimensional leaf. -/

def Bottom (K : ℕ) (a : Row) := ∀ i, K≤ i → a.coeff i=0

theorem Bottom.bound (p : Bottom K a) (q : Bottom K b) : bump a K=bump b K :=
  Row.bump_eq_of_jump_le (Row.jump_le_iff.mpr fun i h => (p i h).trans (q i h).symm)

theorem Bottom.less (p : Bottom K a) (q : Table.InBand K i b) : a<b := by
  apply Row.lt_iff.mpr
  refine ⟨K,fun j h => (p j h.le).trans (q.2 j h).symm,?_⟩
  rw [p K le_rfl,q.1]
  exact Nat.zero_lt_succ _

structure Gear (F : Frame) (K S x : ℕ) (a : Row) : Prop where
  early : x<S
  prior : Bottom K a
  above : 2<a
  endAt : Tail F x a K
  bounded : bump a K≤F.limit
  full : ∀ ⦃y⦄, x<y → y<S → F.arrow a x y

namespace Gear
variable (p₀ : Gear F K S x a)
include p₀

theorem maximal (q : In F x b) (h : Bottom K b) : b≤a :=
  p₀.endAt.maximal q ((Row.lt_bump _ _).trans_eq (h.bound p₀.prior))

theorem strict (f : Strict F K) (k : 0<K) (q : Gear F K S y b) (l : x<y) : a<b := by
  have t : bump a 0<bump a K := Row.bump_strictMono_exponent a k
  have w := f.grows (p₀.full l q.early) (t.trans_le p₀.bounded)
  exact (Row.lt_bump _ _).trans_le (q.endAt.maximal w (t.trans_eq (p₀.prior.bound q.prior)))

theorem earlier (q : Table.InBand K i b) : a<b := p₀.prior.less q

end Gear

namespace Stroke
variable (v₀ : Stroke F G K c u b)
local notation "f" => OmegaY.PTO.old c u
include v₀

theorem copied_arrow (e : F.arrow s x y) : G.arrow (v₀.copy.row x s) (f x) (f y) := by
  have t := v₀.copy.direct e
  rwa [v₀.col,v₀.col] at t

theorem moved_gear (p : Gear F K S x a) (v : Room F K S) (e₀ : u<S) :
    Gear G K (f S) (f x) (v₀.copy.row x a) := by
  have w : Bottom K (v₀.copy.row x a) := fun i h => (v₀.copy.high _ _ _ h).trans (p.prior i h)
  have y := v₀.copy.keep (p.early.trans (Nat.lt_of_succ_le v.endAt.le))
    (v.strict.protect p.endAt)
  rw [v₀.col] at y
  refine ⟨old_strict _ _ p.early,w,p.above.trans_le (v₀.copy.later _ _),y.toTail,
    (w.bound p.prior).trans_le (p.bounded.trans_eq v₀.limit.symm),?_⟩
  intro z l h
  rcases lt_or_ge z u with t|t
  · have k : x< c := lt_of_not_ge fun g => (l.trans t).not_ge (v₀.align.ahead g)
    rw [v₀.static k,old_lt k]
    rw [old_lt k] at l
    exact (v₀.left_edge t).mpr (p.full l (t.trans e₀))
  obtain ⟨z,_,rfl⟩ := v₀.align.tail_pos t
  exact v₀.copied_arrow (p.full ((old_strict _ _).lt_iff_lt.mp l)
    ((old_strict _ _).lt_iff_lt.mp h))

theorem earlier_gear (p : Gear F K S x a) (v : Room F K S) (e : x< c) (h₀ : u<S) :
    Gear G K (f S) x a := by
  have h := v₀.moved_gear p v h₀
  rwa [v₀.static e,old_lt e] at h

end Stroke
#print axioms Stroke.moved_gear
end
end YNext.TreeBook
