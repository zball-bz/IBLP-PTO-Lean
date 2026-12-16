import GapNext.DormantResult

/-! Separated siblings. A child can still pay at the bottom row. Only genuine terminal preparations are allowed. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Fan
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

structure Separated (n : ℕ) (D : Scores) : Prop where
  valid : D.Valid 2 n
  cap : ∀ {x y}, Star D n x y → D 1 x y=1
  rise : ∀ {x y}, Star D n x y → D 0 y y=D 0 x x+1
  separate : ∀ {x y}, Star D n x y → ∀ {a b}, x<a → a<y → y≤b → b<n → D 0 a b=0
  low_child : ∀ {x y}, Star D n x y → ∀ {b}, y<b → b<n → D 0 y b ≤ 1
  small : ∀ {x y}, Star D n x y → D 0 x x=1 → ∀ {a}, x<a → a≤y → Star D n x a
  last : ∀ {x y}, Star D n x y → D 0 x x=1 → ∀ {b}, y<b → b<n → 0<D 0 y b →
    b=y+1 ∧ ∀ {z}, b<z → z<n → D 0 b z=0

structure Charge (D : Scores) (u c k j : ℕ) : Prop extends Fire D u c k j where
  sep : Separated (u+1) D

theorem Separated.low (d : Separated n D) : Score.Valid (D 0) n := d.valid.layer (by decide)
theorem Separated.full (d : Separated n D) (e : Star D n x y) : D 0 x y=D 0 x x :=
  d.valid.lower (by decide) (by decide) e.lt e.last e.hit
theorem Separated.trim (d : Separated n D) (l : m≤n) : Separated m D := by
  have lift {x y} (e : Star D m x y) : Star D n x y := ⟨e.lt,e.last.trans_le l,e.hit⟩
  refine ⟨Dormant.valid_trim d.valid l,fun e => d.cap (lift e),fun e => d.rise (lift e),
    fun {_ _} e {_ _} a b v r => d.separate (lift e) a b v (r.trans_le l),
    fun {_ _} e {_} b v => d.low_child (lift e) b (v.trans_le l),?_,?_⟩
  · intro x y e i a f b
    exact ⟨f,b.trans_lt e.last,(d.small (lift e) i f b).hit⟩
  intro x y e i b a f t
  have v := d.last (lift e) i a (f.trans_le l) t
  exact ⟨v.1,fun q p => v.2 q (p.trans_le l)⟩

namespace Charge
variable (H : Charge D u c k j)
include H
theorem un : u<u+1 := by have := H.lt;omega
theorem live : 0<D 0 c u := H.toFire.low H.sep.valid
theorem next_ok : (D.copy c u k j).Valid 2 (u+(u-c)+1) := H.toFire.valid H.sep.valid

theorem higher (l : 0<k) : Star D (u+1) c u := by
  have := H.tier
  obtain rfl : k=1 := by omega
  exact ⟨H.lt,Nat.lt_succ_self _,(Nat.succ_pos _).trans_le H.fee⟩

theorem zero (l : 0<k) : j=0 := by
  have f := H.fee
  have := H.tier
  rw [show k=1 by omega,H.sep.cap (H.higher l)] at f
  omega

theorem child (e : Star D (u+1) x c) : k=0 ∧ j=0 := by
  have h := H.sep.low_child e H.lt H.un
  have v := H.sep.rise e
  have l := H.sep.low.diag (e.lt.trans e.last)
  rcases Nat.eq_zero_or_pos k with rfl|p
  · have := H.fee
    omega
  have := H.sep.full (H.higher p)
  omega

theorem up_cap : Score.cap (D 1) u k j 1=0 := by
  rcases Nat.eq_zero_or_pos k with rfl|p
  · rfl
  rw [H.zero p,show k=1 by have := H.tier;omega]
  rfl

theorem forced (e : Star D (u+1) x y) (a : x<c) (b : c≤y) : c=y ∧ k=0 ∧ j=0 := by
  rcases b.lt_or_eq with t|rfl
  · exact False.elim (H.live.ne' (H.sep.separate e a t (Nat.le_of_lt_succ e.last) H.un))
  exact ⟨rfl,H.child e⟩

theorem tier_iff (e : Star D (u+1) x y) :
    Score.branch (D 0) c k 0 x ↔ Score.branch (D 0) c k 0 y := by
  have m := H.sep.rise e
  by_cases p : D 0 c c ≤ D 0 x y
  · exact H.sep.low.branch_iff e.lt.le e.last p
  rw [H.sep.full e] at p
  apply iff_of_false
  · rintro ⟨_,l,z⟩
    rcases l.lt_or_eq with v|rfl
    · exact p (z.trans (H.sep.low.strict v (e.lt.trans e.last)).le)
    exact p le_rfl
  rintro ⟨a,l,z⟩
  rcases l.lt_or_eq with f|rfl
  · have := H.sep.low.strict f e.last
    omega
  exact a.ne (H.child e).1.symm

#print axioms tier_iff
end Charge
end Fan
end GapStudy.GapNext.Leaf

