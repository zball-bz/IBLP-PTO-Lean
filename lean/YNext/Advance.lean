import YNext.Grid

/-! A working last column is retained. The abstract parent rules are
proved later both for the opening diagonal and for one actual Y cut. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

open OneY.PairPTO (Price)
open OneY.PairPTO.Price (old old_of_lt old_of_ge old_cut old_strict)
namespace Chart
variable {Q V : ℕ → ℕ → Option ℕ} {f g : ℕ → ℕ → ℕ} {H : ℕ}

structure Move (x c k : ℕ) (Q V : ℕ → ℕ → Option ℕ) : Prop where
  keep : ∀ j, j<x → ∀ t, V t j=Q t j
  seam : ∀ t, t<k → V t x=Q t x
  shift : ∀ j, c≤j → j≤x → ∀ t, (j=c → k ≤ t) →
    V t (j+(x-c)) = (Q t j).map (old c x)

theorem Move.last (m : Move x c k Q V) (d : c<x) (a : Q k x = some c) :
    V k (x+(x-c))=some x := by
  rw [m.shift x d.le le_rfl k (fun _ => le_rfl),a,Option.map_some,old_cut d]

end Chart
end YNext
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

open OneY.PairPTO (Price)
open OneY.PairPTO.Price (old old_of_lt old_of_ge old_cut old_strict)
namespace Chart
variable {Q V : ℕ → ℕ → Option ℕ} {f g : ℕ → ℕ → ℕ} {H : ℕ}

namespace Work
variable (a : Work X x c k H f Q)
include a
local notation "C" => active X
local notation "P" => Line.pivot (active X)
local notation "L" => Line.minPt (active X)
local notation "N" => X.length
local notation "K" => dim (active X)
local notation "W" => IBLP.copy X
local notation "σ" => shiftPt X
local notation "dlt" => (x-c)
local notation "fwd" => push X x c f

theorem stamp_old (l : j<x) (t0 : t<H) (e : Q t j=some i) :
    i<j ∧ Stamp W fwd i j t := by
  obtain ⟨d,g⟩ := a.edge l.le t0 (by omega) e
  have p := a.grid.pos (Nat.lt_succ_of_lt l) t0
  have h : f j (t+1)<N := by rw [←a.endAt];exact a.grid.ord l (Nat.lt_succ_self _) t0 a.slot
  refine ⟨d,?_,?_,?_⟩
  · rw [a.kept l,a.cut.kept p h];exact g.dim
  · intro s b
    rw [a.kept l,a.kept (d.trans l),a.cut.kept p h]
    exact g.left _ b
  intro s b
  rw [a.kept l,a.kept l,a.cut.kept p h]
  exact g.right _ b

theorem stamp_seam (l : t<k) (e : Q t x=some i) :
    i<x ∧ Stamp W fwd i x t := by
  have z := l.trans a.slot
  obtain ⟨d,g⟩ := a.edge le_rfl z (fun _ => l.le) e
  have p := a.grid.pos (Nat.lt_succ_self _) z
  have h : f x (t+1)<N := by rw [←a.endAt];exact a.grid.climb (Nat.lt_succ_self _) (Nat.succ_lt_succ l) a.slot
  have v := Nat.succ_le_succ l.le
  refine ⟨d,?_,?_,?_⟩
  · rw [a.seam v,a.cut.kept p h];exact g.dim
  · intro s b
    rw [a.seam v,a.kept d,a.cut.kept p h]
    exact g.left _ b
  intro s b
  rw [a.seam v,a.seam (b.trans v),a.cut.kept p h]
  exact g.right _ b

theorem stamp_shift (l : c≤j) (b : j≤x) (z : t<H)
    (hi : j=x → t≤k) (lo : j=c → k≤t) (e : Q t j=some i) :
    old c x i<j+dlt ∧ Stamp W fwd (old c x i) (j+dlt) t := by
  obtain ⟨d,g⟩ := a.edge b z hi e
  have p := a.post l b lo z
  have h := a.active_line b z hi
  have tr := a.cut.face p h
  have r := (a.cut.row (a.cut.live p h)).sh
  refine ⟨by rw [←old_of_ge (u:=x) l];exact old_strict d,?_,?_,?_⟩
  · rw [a.shifted l,dim_map tr,g.dim]
  · intro s m
    have size : s<(line X (f j (t+1))).pts.length := by
      have a' := g.dim
      unfold dim at a'
      have := r.within
      omega
    rw [a.shifted l,tr.val size,g.left _ m,a.moved (d.le.trans b) (m.trans z)]
  intro s m
  rw [a.shifted l,dst_map tr r (m.trans_eq g.dim.symm),g.right _ m,a.shifted l]

theorem advance (m : Move x c k Q V) : Work W (x+dlt) x k H fwd V := by
  refine ⟨a.cut.more,a.shape,a.slot,a.top_next,m.last a.cx a.which,?_⟩
  intro i j t l b ht e
  by_cases low : j<x
  · rw [m.keep j low t] at e
    exact a.stamp_old low b e
  by_cases seam : j=x ∧ t<k
  · obtain ⟨rfl,y⟩ := seam
    rw [m.seam _ y] at e
    exact a.stamp_seam y e
  obtain ⟨w,u,h,rfl⟩ := a.split_col l (Nat.le_of_not_gt low)
  have cond : w=c → k≤t := by
    intro g
    have := a.cx
    omega
  rw [m.shift _ u h _ cond] at e
  obtain ⟨p,g,rfl⟩ := Option.map_eq_some_iff.mp e
  exact a.stamp_shift u h b (fun j => ht (by rw [j])) cond g

#print axioms advance
end Work
end Chart
end YNext
