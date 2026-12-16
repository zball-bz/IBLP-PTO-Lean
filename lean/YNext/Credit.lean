import YNext.Money

/-! Reflection can be used in two distinct ways: replace the entire
last name by the cut, or keep the last name and leave the cut available.
Both actions are non-increasing on all the old parameters. -/
namespace YNext.Priced
open OneY.PairPTO
variable {r H k i j l n m : ℕ}
variable {p q w : Fee r H} {x y z a b c : Name r H}
variable {f g : Name r H → Name r H} {S T : Finset (Name r H)}

open Classical

def Below (S : Finset (Name r H)) (y : Name r H) := ∀ x∈S, x≤y

structure Compress (S : Finset (Name r H)) (y : Name r H) (p : Fee r H)
    (f : Name r H → Name r H) : Prop where
  strict : ∀ a∈S, ∀ b∈S, a<b → f a<f b
  down : ∀ a∈S, f a≤a
  pins : ∀ a, a.anchor → f a=a
  active : ∀ a∈S, a.free → (f a).free
  internal : ∀ q a b, q.root∈S → a∈S → b∈S → b<y → Cost q a b →
    Cost (q.map f) (f a) (f b)
  last : ∀ q a, q.root∈S → a∈S → q.Before p → Cost q a y →
    Cost (q.map f) (f a) (f y)

structure Pull (S : Finset (Name r H)) (x y : Name r H) (p : Fee r H)
    (f : Name r H → Name r H) : Prop extends Compress S y p f where
  cut : f y=x
  fixed : ∀ a, a<x → f a=a
  low : ∀ a∈S, a<y → f a<x

namespace Compress
theorem stable (S : Finset (Name r H)) (y : Name r H) (p : Fee r H) :
    Compress S y p id :=
  ⟨fun _ _ _ _ h => h,fun _ _ => le_rfl,fun _ _ => rfl,fun _ _ h => h,
    fun _ _ _ _ _ _ _ h => h,fun _ _ _ _ _ h => h⟩

theorem lower (e : Compress S y p f) (u : T⊆S) : Compress T y p f :=
  ⟨fun _ a _ b => e.strict _ (u a) _ (u b),fun _ a => e.down _ (u a),e.pins,
    fun _ a => e.active _ (u a),fun _ _ _ h a b => e.internal _ _ _ (u h) (u a) (u b),
    fun _ _ h a => e.last _ _ (u h) (u a)⟩

theorem carry (e : Compress S y p f) (h : x∈S) (u : z∈S) (q : x≤z) : f x≤f z := by
  rcases q.eq_or_lt with rfl|a
  · exact le_rfl
  exact (e.strict _ h _ u a).le

theorem move (e : Compress S y p f) (u : q.root∈S) (v : p.root∈S)
    (h : q.Before p) : (q.map f).Before (p.map f) :=
  h.imp_right (fun t => ⟨t.1,e.strict _ u _ v t.2⟩)

theorem chain (a : Compress S y p f) (b : Compress T (f y) (p.map f) g)
    (u : y∈S) (v : p.root∈S) (e : ∀ x∈S, f x∈T) :
    Compress S y p (g ∘ f) := by
  refine ⟨fun _ m _ n h => b.strict _ (e _ m) _ (e _ n) (a.strict _ m _ n h),
    fun _ m => (b.down _ (e _ m)).trans (a.down _ m),?_,
    fun _ m h => b.active _ (e _ m) (a.active _ m h),?_,?_⟩
  · intro x m;rw [Function.comp_apply,a.pins _ m,b.pins _ m]
  · intro q x z t m n l h
    exact b.internal (q.map f) _ _ (e _ t) (e _ m) (e _ n) (a.strict _ n _ u l)
      (a.internal _ _ _ t m n l h)
  intro q x t m l h
  exact b.last (q.map f) _ (e _ t) (e _ m) (a.move t v l) (a.last _ _ t m l h)

end Compress

theorem transfer (g : Cost p x y) (s : Below S y) :
    ∃ f, Pull S x y p f := by
  let D := insert x (S.filter (fun a => a<y))
  have bd : ∀ a∈D, a<y := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|w
    · exact g.lt
    exact (Finset.mem_filter.mp w).2
  have mem : ∀ a∈S, a<y → a∈D :=
    fun _ m l => Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,l⟩)
  let T := D.image Name.raw
  have lift : ∀ a∈D, a.raw∈T := fun _ h => Finset.mem_image_of_mem _ h
  have u : x.raw∈T := lift _ (Finset.mem_insert_self ..)
  have b : ∀ a∈T, Window.lt a y.raw := by
    intro a h
    obtain ⟨v,q,rfl⟩ := Finset.mem_image.mp h
    exact Name.less.mp (bd _ q)
  obtain ⟨F,order,limit,fix,free,inner,cheap⟩ := Window.reflect T u b g
  let f := fun a : Name r H =>
    if a=y then x else if a∈D then Name.mk (F a.raw) else a
  have endAt : f y=x := by simp [f]
  have val : ∀ a∈D, (f a).raw=F a.raw := by
    intro a m
    simp [f,(bd a m).ne,m]
  have fixed : ∀ a, a<x → f a=a := by
    intro a h
    by_cases m : a∈D
    · exact Name.ext ((val _ m).trans (fix _ (lift _ m) (Name.less.mp h)))
    simp [f,(h.trans g.lt).ne,m]
  have low : ∀ a∈S, a<y → f a<x := by
    intro a h l
    apply Name.less.mpr
    rw [val _ (mem _ h l)]
    exact limit _ (lift _ (mem _ h l))
  refine ⟨f,⟨?_,?_,fun a t => fixed _ (Name.before t g.left),?_,?_,?_⟩,endAt,fixed,low⟩
  · intro a m b n l
    have a0 := l.trans_le (s b n)
    rcases (s _ n).eq_or_lt with rfl|t
    · rw [endAt];exact low _ m a0
    apply Name.less.mpr
    rw [val _ (mem _ m a0),val _ (mem _ n t)]
    exact order _ (lift _ (mem _ m a0)) _ (lift _ (mem _ n t)) (Name.less.mp l)
  · intro a m
    rcases (s _ m).eq_or_lt with rfl|t
    · rw [endAt];exact g.lt.le
    rcases lt_or_ge a x with h|h
    · rw [fixed _ h]
    exact (low _ m t).le.trans h
  · intro a m z
    rcases (s _ m).eq_or_lt with rfl|t
    · rw [endAt];exact g.left
    unfold Name.free
    rw [val _ (mem _ m t)]
    exact free _ (lift _ (mem _ m t)) z
  · intro q a b v m n l e
    have i := mem _ m (e.lt.trans l)
    have j := mem _ n l
    have k := mem _ v (e.root.trans_lt (e.lt.trans l))
    unfold Cost
    rw [Fee.map]
    dsimp only
    rw [val _ k,val _ i,val _ j]
    exact inner _ _ _ _ (lift _ k) (lift _ i) (lift _ j) e
  intro q a v m l e
  have i := mem _ m e.lt
  have k := mem _ v (e.root.trans_lt e.lt)
  unfold Cost
  rw [Fee.map];dsimp only
  rw [endAt,val _ k,val _ i]
  exact cheap _ _ _ (lift _ k) (lift _ i)
    (l.imp_right (fun d => ⟨d.1,Name.less.mp d.2⟩)) e

#print axioms transfer
end YNext.Priced
