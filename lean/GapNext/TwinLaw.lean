import GapNext.FanResult

/-! Two high children may overlap at the bottom row. Every later child in such a pair has a separate interval of true low descendants. -/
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

structure Pair (n : ℕ) (D : Scores) (a t z : ℕ) : Prop where
  first : Star D n a t
  last : Star D n a z
  lt : t<z
  low : 0<D 0 t z

def Second (n : ℕ) (D : Scores) (z : ℕ) := ∃ a t, Pair n D a t z

structure Core (n : ℕ) (D : Scores) : Prop where
  valid : D.Valid 2 n
  cap : ∀ {x y}, Star D n x y → D 1 x y=1
  rise : ∀ {x y}, Star D n x y → D 0 y y=D 0 x x+1
  interval : ∀ {x y}, x<y → y<n → 0<D 0 x y → ∀ {t}, x<t → t<y → 0<D 0 x t
  low_child : ∀ {x y}, Star D n x y → ∀ {b}, y<b → b<n → D 0 y b ≤ 1
  narrow : ∀ {x y}, Star D n x y → ∀ {t}, x<t → t<y → 0<D 0 t y →
    Star D n x t ∧ 1<D 0 x x ∧ ∀ {i}, x < i → i < t → D 0 i t=0
  small : ∀ {x y}, Star D n x y → D 0 x x=1 → ∀ {t}, x<t → t≤y → Star D n x t
  last : ∀ {x y}, Star D n x y → D 0 x x=1 → ∀ {b}, y<b → b<n → 0<D 0 y b →
    b=y+1 ∧ ∀ {z}, b<z → z<n → D 0 b z=0

def Cheap (n : ℕ) (D : Scores) (z : ℕ) : Prop :=
  ∀ {x}, z<x → x<n → 0<D 0 z x → ∀ {p}, p≤z → D 0 p x ≤ 1

structure Shape (n : ℕ) (D : Scores) : Prop extends Core n D where
  cheap : ∀ {z}, Second n D z → ∀ {x}, z<x → x<n → 0<D 0 z x →
    ∀ {p}, p≤z → D 0 p x ≤ 1

structure Move (D : Scores) (u c k j : ℕ) : Prop extends Fire D u c k j where
  d : Core (u+1) D

structure Charge (D : Scores) (u c k j : ℕ) : Prop extends Move D u c k j where
  localCheap : ∀ {z}, Second (u+1) D z → Cheap (u+1) D z

theorem Charge.shape (H : Charge D u c k j) : Shape (u+1) D :=
  ⟨H.d,H.localCheap⟩

theorem star_mono (s : Star D m x y) (l : m≤n) : Star D n x y :=
  ⟨s.lt,s.last.trans_le l,s.hit⟩

theorem pair_mono (s : Pair m D a t z) (l : m≤n) : Pair n D a t z :=
  ⟨star_mono s.first l,star_mono s.last l,s.lt,s.low⟩

theorem second_mono (s : Second m D z) (l : m≤n) : Second n D z := by
  obtain ⟨a,t,s⟩ := s
  exact ⟨a,t,pair_mono s l⟩

theorem Second.last (s : Second n D z) : z<n := by
  obtain ⟨a,t,s⟩ := s
  exact s.last.last

namespace Core
variable (d : Core n D)
include d

theorem trim (l : m≤n) : Core m D := by
  refine ⟨Dormant.valid_trim d.valid l,fun e => d.cap (star_mono e l),
    fun e => d.rise (star_mono e l),fun f e => d.interval f (e.trans_le l),
    fun {_ _} e {_} p v => d.low_child (star_mono e l) p (v.trans_le l),?_,?_,?_⟩
  · intro x y e t p q h
    obtain ⟨s,g,w⟩ := d.narrow (star_mono e l) p q h
    exact ⟨⟨p,q.trans e.last,s.hit⟩,g,w⟩
  · intro x y e f t p q
    exact ⟨p,q.trans_lt e.last,(d.small (star_mono e l) f p q).hit⟩
  intro x y e f b a r h
  have p := d.last (star_mono e l) f a (r.trans_le l) h
  exact ⟨p.1,fun l' v => p.2 l' (v.trans_le l)⟩

theorem low : Score.Valid (D 0) n := d.valid.layer (by decide)
theorem full (e : Star D n x y) : D 0 x y=D 0 x x :=
  d.valid.lower (by decide) (by decide) e.lt e.last e.hit

theorem chain (f : x≤y) (g : y≤z) (v : z<n) (a : 0<D 0 x y) (b : 0<D 0 y z) :
    0<D 0 x z := by
  have := d.low.same_le f g v
  omega

theorem reach (f : x≤y) (g : y≤z) (v : z<n) (p : 0<D 0 x z) : 0<D 0 x y := by
  rcases f.lt_or_eq with e|rfl
  · rcases g.lt_or_eq with l|rfl
    · exact d.interval (e.trans l) v p e l
    exact p
  exact d.low.diag (g.trans_lt v)

theorem tiny (s : Star D n x y) (h : D 0 x x=1) (p : x<t) (q : t<y) :
    D 0 t y=0 :=
  Nat.eq_zero_of_not_pos fun l => (d.narrow s p q l).2.1.ne h.symm

theorem unique (s : Star D n x y) (t : Star D n z y) : x=z := by
  have e (a b : ℕ) (f : Star D n a y) (g : Star D n b y) (l : a<b) : False := by
    have v := d.low.same l g.lt g.last
    rw [d.full f,d.full g] at v
    have := d.low.strict l (g.lt.trans g.last)
    have := d.rise f
    have := d.rise g
    omega
  exact le_antisymm (not_lt.mp (e _ _ t s)) (not_lt.mp (e _ _ s t))

theorem no_third (s : Second n D t) (e : Star D n x y)
    (a : x<t) (b : t<y) : D 0 t y=0 := by
  obtain ⟨p,q,s⟩ := s
  by_contra! h
  obtain ⟨l,_,v⟩ := d.narrow e a b (Nat.pos_of_ne_zero h)
  obtain rfl := d.unique l s.last
  exact s.low.ne' (v s.first.lt s.lt)

theorem no_bud (e : Star D n c u) (p : c<z) (q : z≤u)
    (f : Second n D z) : 1<D 0 c c := by
  have g := d.low.diag (e.lt.trans e.last)
  by_contra! a
  obtain ⟨x,t,f⟩ := f
  obtain rfl := d.unique (d.small e (by omega) p q) f.last
  exact f.low.ne' (d.tiny f.last (by omega) f.first.lt f.lt)

end Core
theorem Shape.trim (d : Shape n D) (l : m≤n) : Shape m D :=
  ⟨d.toCore.trim l,fun {_} s {_} p v => d.cheap (second_mono s l) p (v.trans_le l)⟩
#print axioms Core.no_third
end Twin
end GapStudy.GapNext.Leaf
