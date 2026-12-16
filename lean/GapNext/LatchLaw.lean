import GapNext.TwinResult

/-! An exception to low isolation may be confined to the last child of a four-column block. Its last column carries precisely the second low row of its hub. -/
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

namespace Latch

structure Hazard (n : ℕ) (D : Scores) (z x p : ℕ) : Prop where
  second : Second n D z
  lt : z<x
  last : x<n
  live : 0<D 0 z x
  left : p≤z
  wide : 1<D 0 p x

theorem Hazard.trim (e : Hazard m D z x p) (l : m≤n) : Hazard n D z x p :=
  ⟨second_mono e.second l,e.lt,e.last.trans_le l,e.live,e.left,e.wide⟩

theorem Hazard.read (e : Hazard n D z x p) (g : Agree n D E) : Hazard n E z x p :=
  ⟨g.second e.second,e.lt,e.last,e.live.trans_eq (g (by decide) e.lt.le e.last),e.left,
    e.wide.trans_eq (g (by decide) (e.left.trans e.lt.le) e.last)⟩

variable {tight : Bool}

structure Block (n : ℕ) (D : Scores) (z x p : ℕ) (tight : Bool := true) : Prop where
  pos : z=p+2
  endAt : x=p+3
  hi : D 0 x x=3
  span : ∀ {y}, p≤y → y≤x → D 0 p y=2
  roof : ∀ {y}, x≤y → y<n → D 1 p y=0
  sink : ∀ {i y}, p < i → i≤x → x<y → y<n → D 0 i y=0
  protect : tight=true → ∀ {w}, Second n D w → w<x → 0<D 0 w x →
    ∀ {y}, x<y → y<n → D 0 w y=0

structure Chart (n : ℕ) (D : Scores) (tight : Bool := true) : Prop where
  d : Core n D
  rule : ∀ {z x p}, Hazard n D z x p → Block n D z x p tight

theorem Chart.trim (g : Chart n D tight) (l : m≤n) : Chart m D tight := by
  refine ⟨g.d.trim l,?_⟩
  intro z x p f
  have h := g.rule (f.trim l)
  exact ⟨h.pos,h.endAt,h.hi,h.span,fun a b => h.roof a (b.trans_le l),
    fun a b c d => h.sink a b c (d.trans_le l),
    fun t {_} s a b {_} c d => h.protect t (second_mono s l) a b c (d.trans_le l)⟩

theorem Chart.read (g : Chart n D tight) (l : Agree n D E) : Chart n E tight := by
  refine ⟨l.core g.d,?_⟩
  intro z x p f
  have h := g.rule (f.read l.symm)
  refine ⟨h.pos,h.endAt,(l (by decide) le_rfl f.last).symm.trans h.hi,?_,?_,?_,?_⟩
  · intro y a b
    exact (l (by decide) a (b.trans_lt f.last)).symm.trans (h.span a b)
  · intro y a b
    exact (l (by decide) ((f.left.trans f.lt.le).trans a) b).symm.trans (h.roof a b)
  · intro i y a b c d
    exact (l (by decide) (b.trans c.le) d).symm.trans (h.sink a b c d)
  intro t w s a b y c d
  exact (l (by decide) (a.trans c).le d).symm.trans (h.protect t (Agree.second l.symm s)
    a (b.trans_eq (l (by decide) a.le f.last).symm) c d)

def Bottom (D : Scores) (u k j : ℕ) : Prop := k=0 → j=0 → D 0 u u=2

structure Step (D : Scores) (u c k j : ℕ) (tight : Bool := true) : Prop extends Move D u c k j where
  chart : Chart (u+1) D tight
  bottom : Bottom D u k j

theorem Chart.left (h : Chart n D tight) (e : Hazard n D z x p) (l : a<p) :
    D 0 a x≤1 := by
  by_contra! p'
  have f := h.rule (p:=a) ⟨e.second,e.lt,e.last,e.live,l.le.trans e.left,p'⟩
  have := (h.rule e).pos
  have := f.pos
  omega

theorem Chart.outside (h : Chart n D tight) (e : Hazard n D z x p) (l : a<p)
    (q : p≤y) (r : y≤x) : D 0 a y≤1 := by
  have f := h.rule e
  have w := h.left e l
  have t := h.d.low.same_le l.le (e.left.trans e.lt.le) e.last
  have g := h.d.low.same_le l.le q (r.trans_lt e.last)
  rw [f.span (e.left.trans e.lt.le) le_rfl] at t
  rw [f.span q r] at g
  omega

#print axioms Chart.outside
end Latch
end Twin
end GapStudy.GapNext.Leaf
