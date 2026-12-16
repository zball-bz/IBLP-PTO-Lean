import GapNext.ShutterDescent

/-! Project onto an arbitrary increasing collection of columns of low height at least three. Any earlier active second-row root of a hazard must have been removed. -/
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

variable {f : ℕ → ℕ}
def crop (D : Scores) (f : ℕ → ℕ) : Scores := fun i x y => D i (f x) (f y)

structure Selection (m n : ℕ) (D : Scores) (f : ℕ → ℕ) : Prop where
  mono : ∀ {x y}, x<y → y<m → f x<f y
  live : ∀ {x}, x<m → f x<n
  high : ∀ {x}, x<m → 2<D 0 (f x) (f x)

namespace Selection
variable (S : Selection m n D f)
include S

theorem lift (g : Star (crop D f) m x y) : Star D n (f x) (f y) :=
  ⟨S.mono g.lt g.last,S.live g.last,g.hit⟩

theorem liftPair (g : Pair m (crop D f) a t z) :
    Pair n D (f a) (f t) (f z) :=
  ⟨S.lift g.first,S.lift g.last,S.mono g.lt g.last.last,g.low⟩

theorem shape (h : Dry n D) : Shape m (crop D f) := by
  have T {x y} (g : Star (crop D f) m x y) : 1<crop D f 0 x x :=
    (by decide : 1<2).trans (S.high (g.lt.trans g.last))
  refine ⟨⟨⟨?_,?_⟩,fun g => h.cap (S.lift g),fun g => h.rise (S.lift g),?_,?_,?_,
    fun g e => ((T g).ne e.symm).elim,fun g e => ((T g).ne e.symm).elim⟩,?_⟩
  · intro i l
    have d := h.valid.layer l
    exact ⟨fun v => d.diag (S.live v),fun e v => d.bound (S.mono e v) (S.live v),
      fun e v => d.strict (S.mono e v) (S.live v),
      fun e q v => d.same (S.mono e (q.trans v)) (S.mono q v) (S.live v)⟩
  · intro i j x y l b e v
    exact h.valid.lower l b (S.mono e v) (S.live v)
  · intro x y l v e t a b
    exact h.interval (S.mono l v) (S.live v) e (S.mono a (b.trans v)) (S.mono b v)
  · intro x y e a l v
    exact h.low_child (S.lift e) (S.mono l v) (S.live v)
  · intro x y g t p q e
    have w := q.trans g.last
    obtain ⟨a,_,b⟩ := h.narrow (S.lift g) (S.mono p w) (S.mono q g.last) e
    exact ⟨⟨p,w,a.hit⟩,T g,fun l r => b (S.mono l (r.trans w)) (S.mono r w)⟩
  intro z g x l v w p r
  obtain ⟨a,b,u⟩ := g
  by_contra! e
  have r' : f p≤f z :=
    r.lt_or_eq.elim (fun a => (S.mono a (l.trans v)).le) (fun a => (congrArg f a).le)
  have i := (h.dry ⟨⟨_,_,S.liftPair u⟩,S.mono l v,S.live v,w,r',e⟩).1
  exact (S.high (r.trans_lt (l.trans v))).ne i.symm

theorem rank (h : Dry n D) : minimum m (crop D f) < depth first :=
  (allWidths (center 1 (by decide) (by decide))).bounded (S.shape h)

#print axioms shape
end Selection
end Shutter
end Twin
end GapStudy.GapNext.Leaf
