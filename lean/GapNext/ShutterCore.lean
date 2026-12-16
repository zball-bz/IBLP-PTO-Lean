import GapNext.BroadResult

/-! Any second-row contact is inherited by every later low ancestor of its target. This condition also protects cold components under a low copy. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Twin
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

namespace Shutter
open Latch

def Gate (n : ℕ) (D : Scores) : Prop :=
  ∀ {p x y}, p<x → x<y → y<n → 1<D 0 p y → 0<D 0 x y → 1<D 0 p x

structure Seal (n : ℕ) (D : Scores) (p b : ℕ) : Prop where
  lt : p<b
  roof : ∀ {y}, b≤y → y<n → D 1 p y=0
  stop : ∀ {i y}, p < i → i < b → b≤y → y<n → 0<D 0 i y →
    y=b ∧ D 0 i y≤1 ∧ 2<D 0 y y

structure Dry (n : ℕ) (D : Scores) : Prop extends Core n D where
  gate : Gate n D
  dry : ∀ {z x p}, Hazard n D z x p → D 0 p p=2 ∧
    ∃ b, b≤x ∧ Seal n D p b

structure Action (D : Scores) (u c k j : ℕ) : Prop extends Move D u c k j where
  dry : Dry (u+1) D
  bottom : Bottom D u k j

theorem Dry.trim (h : Dry n D) (l : m≤n) : Dry m D := by
  refine ⟨h.toCore.trim l,fun {_ _ _} a f t => h.gate a f (t.trans_le l),?_⟩
  intro z x p e
  obtain ⟨q,b,a,t⟩ := h.dry (e.trim l)
  exact ⟨q,b,a,t.lt,fun q v => t.roof q (v.trans_le l),
    fun q r s v => t.stop q r s (v.trans_le l)⟩

theorem Gate.ancestor (h : Gate n D) (l : p<x) (r : x≤y) (v : y<n)
    (s : 1<D 0 p y) (e : 0<D 0 x y) : 1<D 0 p x := by
  rcases r.lt_or_eq with g|rfl
  · exact h l g v s e
  exact s

theorem Gate.barrier (h : Gate n D) (d : Core n D) (l : p<x) (r : x≤y) (v : y<n)
    (a : D 0 x x=2) (e : 0<D 0 x y) : D 0 p y≤1 := by
  by_contra! g
  have := h.ancestor l r v g e
  have := d.low.strict l (r.trans_lt v)
  omega

theorem Dry.own (h : Dry n D) (e : Hazard n D z x p) : p<z ∧ D 0 p z=2 := by
  have g := (h.dry e).1
  have l : p<z := by
    rcases e.left.lt_or_eq with t|rfl
    · exact t
    obtain ⟨a,t,f⟩ := e.second
    exact (e.wide.not_ge (h.low_child f.last e.lt e.last)).elim
  have q := h.gate l e.lt e.last e.wide e.live
  have := h.low.bound l e.second.last
  exact ⟨l,by omega⟩

theorem Dry.no_higher (h : Dry n D) (e : Pair n D a t z) (high : 2<D 0 a a)
    (l : z<x) (v : x<n) (f : 0<D 0 z x) : D 0 a x≤1 := by
  by_contra! g
  exact high.ne ((h.dry ⟨⟨_,_,e⟩,l,v,f,e.last.lt.le,g⟩).1).symm

#print axioms Dry.no_higher
end Shutter
end Twin
end GapStudy.GapNext.Leaf
