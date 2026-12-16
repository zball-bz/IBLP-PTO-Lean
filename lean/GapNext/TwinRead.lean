import GapNext.TwinSlice

/-! The local rules are inherited by every contiguous portion of a valid diagram. -/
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

structure View (n : ℕ) (D : Scores) (h m : ℕ) (E : Scores) : Prop where
  extent : h+m≤n
  cell : ∀ {i x y}, i<2 → x≤y → y<m → D i (h+x) (h+y)=E i x y

namespace View
variable (w : View n D h m E)
include w

theorem at_col (v : y<m) : h+y<n := (Nat.add_lt_add_left v _).trans_le w.extent

theorem valid (d : Core n D) : E.Valid 2 m := by
  constructor
  · intro i l
    have q := d.valid.layer l
    constructor
    · intro x v
      rw [←w.cell l le_rfl v]
      exact q.diag (w.at_col v)
    · intro x y f v
      rw [←w.cell l f.le v,←w.cell l le_rfl (f.trans v)]
      exact q.bound (Nat.add_lt_add_left f _) (w.at_col v)
    · intro x y f v
      rw [←w.cell l f.le v,←w.cell l le_rfl v]
      exact q.strict (Nat.add_lt_add_left f _) (w.at_col v)
    intro x y z a b v
    rw [←w.cell l a.le (b.trans v),←w.cell l b.le v,←w.cell l (a.trans b).le v]
    exact q.same (Nat.add_lt_add_left a _) (Nat.add_lt_add_left b _) (w.at_col v)
  intro i j x y p q f v e
  rw [←w.cell q f.le v] at e
  rw [←w.cell (p.trans q) f.le v,←w.cell (p.trans q) le_rfl (f.trans v)]
  exact d.valid.lower p q (Nat.add_lt_add_left f _) (w.at_col v) e

theorem star (e : Star E m x y) : Star D n (h+x) (h+y) :=
  ⟨Nat.add_lt_add_left e.lt _,w.at_col e.last,e.hit.trans_eq (w.cell (by decide) e.lt.le e.last).symm⟩

theorem seen (v : y<m) (e : Star D n (h+x) (h+y)) : Star E m x y :=
  ⟨by have := e.lt;omega,v,e.hit.trans_eq (w.cell (by decide) (by have := e.lt;omega) v)⟩

theorem low (q : x≤y) (v : y<m) (p : 0<E 0 x y) : 0<D 0 (h+x) (h+y) :=
  p.trans_eq (w.cell (by decide) q v).symm

theorem second (s : Second m E z) : Second n D (h+z) := by
  obtain ⟨a,t,s⟩ := s
  exact ⟨_,_,w.star s.first,w.star s.last,Nat.add_lt_add_left s.lt _,w.low s.lt.le s.last.last s.low⟩

theorem core (d : Core n D) : Core m E := by
  refine ⟨w.valid d,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y e
    rw [←w.cell (by decide) e.lt.le e.last,d.cap (w.star e)]
  · intro x y e
    rw [←w.cell (by decide) le_rfl e.last,←w.cell (by decide) le_rfl (e.lt.trans e.last),
      d.rise (w.star e)]
  · intro x y a v p t f g
    rw [←w.cell (by decide) f.le (g.trans v)]
    exact d.interval (Nat.add_lt_add_left a _) (w.at_col v) (w.low a.le v p)
      (Nat.add_lt_add_left f _) (Nat.add_lt_add_left g _)
  · intro x y e b l v
    rw [←w.cell (by decide) l.le v]
    exact d.low_child (w.star e) (Nat.add_lt_add_left l _) (w.at_col v)
  · intro x y e t p q l
    obtain ⟨s,f,g⟩ := d.narrow (w.star e) (Nat.add_lt_add_left p _)
      (Nat.add_lt_add_left q _) (w.low q.le e.last l)
    rw [←w.cell (by decide) le_rfl (e.lt.trans e.last)]
    refine ⟨w.seen (q.trans e.last) s,f,?_⟩
    intro i a b
    rw [←w.cell (by decide) b.le (q.trans e.last)]
    exact g (Nat.add_lt_add_left a _) (Nat.add_lt_add_left b _)
  · intro x y e p t f g
    rw [←w.cell (by decide) le_rfl (e.lt.trans e.last)] at p
    exact w.seen (g.trans_lt e.last) (d.small (w.star e) p
      (Nat.add_lt_add_left f _) (Nat.add_le_add_left g _))
  · intro x y e p b f v l
    rw [←w.cell (by decide) le_rfl (e.lt.trans e.last)] at p
    obtain ⟨s,g⟩ := d.last (w.star e) p (Nat.add_lt_add_left f _) (w.at_col v) (w.low f.le v l)
    refine ⟨by omega,?_⟩
    intro z a b
    rw [←w.cell (by decide) a.le b]
    exact g (Nat.add_lt_add_left a _) (w.at_col b)
theorem shape (d : Shape n D) : Shape m E := by
  refine ⟨w.core d.toCore,?_⟩
  intro z t x p v l b q
  rw [←w.cell (by decide) (q.trans p.le) v]
  exact d.cheap (w.second t) (Nat.add_lt_add_left p _) (w.at_col v) (w.low p.le v l)
    (Nat.add_le_add_left q _)
end View

theorem Agree.core (g : Agree n D E) (d : Core n D) : Core n E :=
  View.core (h:=0) (n:=n) (D:=D)
    ⟨by omega,by intro i x y l q v;simpa only [Nat.zero_add] using g l q v⟩ d

theorem Agree.shape (g : Agree n D E) (d : Shape n D) : Shape n E :=
  View.shape (h:=0) (n:=n) (D:=D)
    ⟨by omega,by intro i x y l q v;simpa only [Nat.zero_add] using g l q v⟩ d

theorem Shape.slice (d : Shape n D) (l : z<n) : Shape (width n D z) (Twin.slice D z) :=
  View.shape (h:=z+1) ⟨width_bound l D,fun _ _ _ => rfl⟩ d

#print axioms View.shape
end Twin
end GapStudy.GapNext.Leaf
