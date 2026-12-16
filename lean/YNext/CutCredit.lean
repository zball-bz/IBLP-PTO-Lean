import YNext.Arena

/-! A paid contraction transports a whole finite group of positions,
rather than only one endpoint. The second reflection uses the grant
reserved inside the receiving group and fixes its largest point. -/
namespace YNext.Priced
open OneY.PairPTO
variable {r H k i j l n m : ℕ}
variable {p q w : Fee r H} {x y z a b c : Name r H}
variable {f g : Name r H → Name r H} {S T : Finset (Name r H)}

open Classical

theorem Fee.down_left (l : p.Before q) (u : f p.root≤p.root) :
    (p.map f).Before q := l.imp_right (fun a => ⟨a.1,u.trans_lt a.2⟩)

theorem Fee.lt_of_le (u : p.Before q ∨ p=q) (l : w.Before p) : w.Before q :=
  u.elim (fun e => l.trans e) (fun e => e ▸ l)

theorem Cost.band (e : Cost p x y) : p.band<r+1 := (Window.rel_shape e.1).1

/-- The old prefix is rolled strictly below the first member of
the receiving group. The terminal point itself is sent to the last
member of that group. -/
structure Pack (S : Finset (Name r H)) (x z y : Name r H) (p : Fee r H)
    (f : Name r H → Name r H) : Prop extends Compress S y p f where
  endAt : f y=z
  below : ∀ a∈S, f a<x
  fix : ∀ a, a<x → f a=a

theorem contract (below : ∀ a∈S, a<y) (loan : Cost p z y) (reserve : Cost w x z)
    (limit : p.Before w ∨ p=w) : ∃ f, Pack S x z y p f := by
  obtain ⟨u,a⟩ := transfer loan (S:=S) (fun i m => (below i m).le)
  let T := S.image u
  have mem : ∀ i∈S, u i∈T := fun _ h => Finset.mem_image_of_mem u h
  have low : ∀ i∈T, i<z := by
    intro i h
    obtain ⟨c,m,rfl⟩ := Finset.mem_image.mp h
    exact a.low _ m (below _ m)
  have room : Below T z := fun _ m => (low _ m).le
  obtain ⟨v,b⟩ := transfer reserve room
  have keep := b.keep reserve room
  let g := pinLast v z
  have z0 : g z=z := if_pos rfl
  refine ⟨g ∘ u,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i m j n l;exact keep.strict _ (mem _ m) _ (mem _ n) (a.strict _ m _ n l)
  · intro i m;exact (keep.down _ (mem _ m)).trans (a.down _ m)
  · intro i h;rw [Function.comp_apply,a.pins _ h];exact keep.pins _ h
  · intro i m h;exact keep.active _ (mem _ m) (a.active _ m h)
  · intro q c d m i j _ e
    exact keep.internal (q.map u) _ _ (mem _ m) (mem _ i) (mem _ j)
      (low _ (mem _ j)) (a.internal _ _ _ m i j (below _ j) e)
  · intro q c m i h e
    have r := a.last _ _ m i h e
    rw [a.cut] at r
    have d := keep.last (q.map u) _ (mem _ m) (mem _ i)
      (Fee.down_left (Fee.lt_of_le limit h) (a.down _ m)) r
    change Cost ((q.map u).map g) _ (g (u y))
    rw [a.cut];exact d
  · rw [Function.comp_apply,a.cut,z0]
  · intro i m
    rw [Function.comp_apply,show g (u i)=v (u i) from Pull.binder (low _ (mem _ m))]
    exact b.low _ (mem _ m) (low _ (mem _ m))
  intro i h
  rw [Function.comp_apply,a.fixed i (h.trans reserve.lt)]
  change pinLast v z i=i
  rw [Pull.binder (h.trans reserve.lt),b.fixed i h]

/-- A complete role has one mark on each side of each of its two
successive prices. All four positions are genuine fair-order names. -/
structure Cluster (r H : ℕ) where
  pos : Fin 4 → Name r H
  strict : StrictMono pos

namespace Cluster
variable {C E : Cluster r H}
def low (C : Cluster r H) := C.pos 0
def high (C : Cluster r H) := C.pos 3
def bank (C : Cluster r H) (p : Fee r H) := Cost p C.low C.high

theorem first (C : Cluster r H) (i : Fin 4) : C.low≤C.pos i := C.strict.monotone (Fin.zero_le _)
theorem last (C : Cluster r H) (i : Fin 4) : C.pos i≤C.high := C.strict.monotone (Fin.le_last _)
theorem span (C : Cluster r H) : C.low<C.high := C.strict (by decide : (0 : Fin 4)<3)

noncomputable def extend (C E : Cluster r H) (f : Name r H → Name r H)
    (x : Name r H) :=
  if h : ∃ i, C.pos i=x then E.pos (Classical.choose h) else f x

theorem old (C E : Cluster r H) (f : Name r H→Name r H) (l : x<C.low) :
    extend C E f x=f x := by
  rw [extend,dif_neg]
  rintro ⟨i,rfl⟩
  exact l.not_ge (C.first i)

theorem mark (C E : Cluster r H) (f : Name r H→Name r H) (i : Fin 4) :
    extend C E f (C.pos i)=E.pos i := by
  have h : ∃ j, C.pos j=C.pos i := ⟨i,rfl⟩
  rw [extend,dif_pos h,C.strict.injective (Classical.choose_spec h)]

end Cluster

#print axioms contract
end YNext.Priced
