import GapNext.DormantSuffix

/-! A dormant high row starts its own component. Its child can still have one
low edge to the next column. Beyond that column neither can be charged. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Dormant
open OneY OneY.Numeric Native
open GapStudy.GapNext.Dynamic (Point Edge depth)
variable {s h : ℕ} {β τ : Point (s+1)} {v t : ZeroY.Expr}

structure Bud (n : ℕ) (D : Scores) (x y : ℕ) : Prop where
  atOne : y=x+1
  top : D 1 x y=1
  floor : D 0 x x=1
  height : D 0 y y=2
  split : Barrier x n D
  short : ∀ {a b}, x<a → a≤x+2 → a<b → b<n → D 0 a b ≤ 1 ∧ (x+2<b → D 0 a b=0)

structure Sleeping (n : ℕ) (D : Scores) : Prop where
  valid : D.Valid 2 n
  stem : ∀ {x y}, Star D n x y → Bud n D x y

structure Far (u : ℕ) (D : Scores) : Prop extends Sleeping (u+1) D where
  far : ∀ {x y}, Star D (u+1) x y → x+2<u

theorem Bud.trim (e : Bud n D x y) (l : m≤n) : Bud m D x y :=
  ⟨e.atOne,e.top,e.floor,e.height,Barrier.trim e.split l,
    fun a b c v => e.short a b c (v.trans_le l)⟩

theorem Sleeping.trim (e : Sleeping n D) (l : m≤n) : Sleeping m D := by
  refine ⟨valid_trim e.valid l,?_⟩
  intro x y s
  exact (e.stem ⟨s.lt,s.last.trans_le l,s.hit⟩).trim l

theorem Far.zero (w : Far u D) (f : Fire D u c k j) : k=0 := by
  rcases Nat.eq_zero_or_pos k with z|v
  · exact z
  have := f.tier
  obtain rfl : k=1 := by omega
  have s : Star D (u+1) c u := ⟨f.lt,Nat.lt_succ_self _,(Nat.succ_pos _).trans_le f.fee⟩
  have := (w.stem s).atOne
  have := w.far s
  omega

theorem Far.split (w : Far u D) (f : Fire D u c 0 j) (s : Star D (u+1) x y) :
    (c=x ∧ j=0) ∨ x+2<c := by
  let a := w.stem s
  have m := w.far s
  have z := f.low w.valid
  have v := Barrier.left a.split (by omega) w.valid f
  rcases v.lt_or_eq with l|rfl
  · exact .inr (lt_of_not_ge fun t => z.ne' ((a.short l t f.lt (Nat.lt_succ_self u)).2 m))
  have p := f.fee.trans ((w.valid.layer (by decide : 0<2)).bound f.lt (Nat.lt_succ_self _))
  rw [a.floor] at p
  exact .inl ⟨rfl,by omega⟩

theorem Fire.star (f : Fire D u c 0 j)
    (s : Star (D.copy c u 0 j) (u+(u-c)+1) x y) :
    (y<u ∧ Star D (u+1) x y) ∨
    (∃ a b,x=old c u a ∧ y=old c u b ∧ Star D (u+1) a b) := by
  have g := s.hit
  unfold Scores.copy at g
  rw [show u+(u-c)+1=u+1+(u-c) by omega] at s
  rcases Neighbour.rect s.lt.le f.lt (Nat.lt_succ_self _) s.last with e|
      ⟨a,b,rfl,rfl,v,l⟩|⟨b,rfl,m,t,d,_⟩
  · rw [Score.copy_internal e] at g
    exact .inl ⟨e,s.lt,e.trans (Nat.lt_succ_self _),g⟩
  · rw [Score.copy_old f.lt v,Score.updated_above (by decide)] at g
    exact .inr ⟨_,_,rfl,rfl,(monotone c u).lt_iff_lt.mp s.lt,l,g⟩
  rw [Score.copy_above f.lt m t d (by decide)] at g
  omega

#print axioms Far.split
end Dormant
end GapStudy.GapNext.Leaf

