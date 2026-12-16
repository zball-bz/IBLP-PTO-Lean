import YNext.NoFill
import OneYTruth.PairPTO.Exact

/-! A lower representation for complete physical columns, plus
a version with the last column cut back to the desired controller.
The extra zero slot turns every selected matrix row into a *positive*
iBLP interface. The parent table contains actual direct parents. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

open OneY.PairPTO (Price)
open OneY.PairPTO.Price (old old_of_lt old_of_ge old_cut old_strict)
namespace Chart
variable {Q V : ℕ → ℕ → Option ℕ} {f g : ℕ → ℕ → ℕ} {H : ℕ}

structure Grid (n H : ℕ) (f : ℕ → ℕ → ℕ) : Prop where
  climb : ∀ {j t u}, j<n → t<u → u≤H → f j t < f j u
  sep : ∀ {i j t}, i<j → j<n → t≤H → f i t < f j 0

theorem Grid.le (a : Grid n H f) (l : i<n) (p : t≤u) (q : u≤H) :
    f i t ≤ f i u := by
  rcases p.eq_or_lt with rfl|d
  · exact le_rfl
  exact (a.climb l d q).le

theorem Grid.ord (a : Grid n H f) (l : i<j) (r : j<n) (u : t≤H) (v : k≤H) :
    f i t < f j k := (a.sep l r u).trans_le (a.le r (Nat.zero_le _) v)

theorem Grid.pos (a : Grid n H f) (l : j<n) (z : t<H) :
    0<f j (t+1) := Nat.zero_lt_of_lt (a.climb l (Nat.zero_lt_succ _) z)

structure Stamp (X : Diagram) (f : ℕ → ℕ → ℕ) (p j t : ℕ) : Prop where
  dim : YNext.dim (line X (f j (t+1))) = t+1
  left : ∀ i, i≤t+1 → (line X (f j (t+1))).atN i=f p i
  right : ∀ i, i≤t+1 → (line X (f j (t+1))).dst i=f j i

theorem Stamp.trim (a : Stamp X f p j t) (h : Y <+: X)
    (l : 0<f j (t+1)) (b : f j (t+1) ≤ Y.length) : Stamp Y f p j t := by
  constructor
  · rw [←lineInitial h b l];exact a.dim
  · intro i e; rw [←lineInitial h b l];exact a.left i e
  intro i e;rw [←lineInitial h b l];exact a.right i e

structure Display (X : Diagram) (n H : ℕ) (f : ℕ → ℕ → ℕ)
    (Q : ℕ → ℕ → Option ℕ) : Prop where
  grid : Grid n H f
  valid : ∀ {j}, j<n → f j H ≤ X.length
  edge : ∀ {i j t}, j<n → t<H → Q t j=some i → i<j ∧ Stamp X f i j t

structure Work (X : Diagram) (x c k H : ℕ) (f : ℕ → ℕ → ℕ)
    (Q : ℕ → ℕ → Option ℕ) : Prop where
  cut : Cut X
  grid : Grid (x+1) H f
  slot : k<H
  endAt : f x (k+1)=X.length
  which : Q k x=some c
  edge : ∀ {i j t}, j≤x → t<H → (j=x → t≤k) →
      Q t j=some i → i<j ∧ Stamp X f i j t

def push (X : Diagram) (x c : ℕ) (f : ℕ → ℕ → ℕ) (j t : ℕ) :=
  if j<x then f j t else shiftPt X (f (j-(x-c)) t)

theorem Display.clip (a : Display X (x+1) H f Q) (p : Path IBLP.D X) (g : Audit X)
    (l : k<H) (q : Q k x=some c) :
    ∃ Y, Y <+: X ∧ Work Y x c k H f Q := by
  let Y := X.take (f x (k+1))
  have h : Y <+: X := List.take_prefix _ _
  have b : f x (k+1) ≤ X.length :=
    (a.grid.le (Nat.lt_succ_self _) l le_rfl).trans (a.valid (Nat.lt_succ_self _))
  have v : Y.length = f x (k+1) := by rw [show Y=X.take (f x (k+1)) from rfl,List.length_take,Nat.min_eq_left b]
  have old : ∀ {i j t}, j≤x → t<H → (j=x → t≤k) → Q t j=some i → i<j ∧ Stamp Y f i j t := by
    intro i j t hj ht cut r
    obtain ⟨w,s⟩ := a.edge (Nat.lt_succ_of_le hj) ht r
    refine ⟨w,s.trim h (a.grid.pos (Nat.lt_succ_of_le hj) ht) ?_⟩
    rw [v]
    rcases hj.eq_or_lt with rfl|z
    · exact a.grid.le (Nat.lt_succ_self _) (Nat.succ_le_succ (cut rfl)) l
    exact (a.grid.ord z (Nat.lt_succ_self _) ht l).le
  have m := (old le_rfl l (fun _ => le_rfl) q).2
  have y : (active Y).pivot=f c (k+1) := by
    rw [←activeLine,v]
    change (line Y (f x (k+1))).atN (dim (line Y (f x (k+1))))=_
    rw [m.dim,m.left _ le_rfl]
  have c0 := (a.edge (Nat.lt_succ_self _) l q).1
  have d := a.grid.pos (Nat.lt_succ_of_lt c0) l
  refine ⟨Y,h,⟨(g.trim h).start (WF030.sound030.ofPath (p.trans (Path.ofPrefix h)))
    (by rw [y];exact d),a.grid,l,v.symm,q,old⟩⟩

theorem Work.drop (a : Work X x c k H f Q) : Display X.dropLast x H f Q := by
  have cap (j : ℕ) (e : j<x) : f j H ≤ X.dropLast.length := by
    have g := a.grid.ord e (Nat.lt_succ_self _) le_rfl a.slot
    change f j H < f x (k+1) at g
    rw [List.length_dropLast,←a.endAt]
    omega
  refine ⟨⟨fun l => a.grid.climb (Nat.lt_succ_of_lt l),fun l h => a.grid.sep l (Nat.lt_succ_of_lt h)⟩,
    fun {j} => cap j,?_⟩
  intro i j t m l e
  obtain ⟨z,s⟩ := a.edge m.le l (by omega) e
  exact ⟨z,s.trim (List.dropLast_prefix _) (a.grid.pos (Nat.lt_succ_of_lt m) l)
    ((a.grid.le (Nat.lt_succ_of_lt m) l le_rfl).trans (cap _ m))⟩

#print axioms Display.clip
#print axioms Work.drop
end Chart
end YNext
