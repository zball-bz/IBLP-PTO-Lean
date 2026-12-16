import YNext.Groups

/-! Simultaneously transport a public column and all four of its
price positions. The public column keeps its own internal grant
even though that grant is more expensive than the payment. -/
namespace YNext.Priced
open OneY.PairPTO
variable {r H k i j l n m : ℕ}
variable {p q w : Fee r H} {x y z a b c : Name r H}
variable {f g : Name r H → Name r H} {S T : Finset (Name r H)}

open Classical

namespace Cluster
variable {C D E : Cluster r H}

noncomputable def cells (C : Cluster r H) := Finset.univ.image C.pos

theorem contains (C : Cluster r H) (i : Fin 4) : C.pos i ∈ C.cells :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

def Full (S : Finset (Name r H)) (C : Cluster r H) := ∀ x∈S, x<C.low ∨ x∈C.cells

theorem Full.parts (h : Full S C) (m : x∈S) : x<C.low ∨ ∃ i, C.pos i=x :=
  (h x m).imp_right fun z => by
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp z
    exact ⟨_,e⟩

theorem Full.below (h : Full S C) : Below S C.high := by
  intro x m
  rcases h.parts m with l|⟨i,rfl⟩
  · exact l.le.trans C.span.le
  exact C.last _

theorem Before.all (h : C.Before D) (i j : Fin 4) : C.pos i<D.pos j :=
  (C.last i).trans_lt (h.trans_le (D.first j))

theorem Before.trans (h : C.Before D) (g : D.Before E) : C.Before E :=
  lt_trans h (D.span.trans g)

end Cluster

variable {C D E : Cluster r H}

structure Shift (S : Finset (Name r H)) (D C : Cluster r H) (p : Fee r H)
    (f : Name r H→Name r H) : Prop where
  strict : ∀ x∈S, ∀ y∈S, x<y → f x<f y
  down : ∀ x∈S, f x≤x
  pins : ∀ x, x.anchor → f x=x
  free : ∀ x∈S, x.free → (f x).free
  low : ∀ x∈S, x<D.low → f x<C.low
  fix : ∀ x, x<C.low → f x=x
  marks : ∀ i, f (D.pos i)=C.pos i
  internal : ∀ q x y, q.root∈S → x∈S → y∈S → y<D.low → Cost q x y →
    Cost (q.map f) (f x) (f y)
  terminal : ∀ q x, q.root∈S → x∈S → x<D.low → q.Before p → Cost q x D.high →
    Cost (q.map f) (f x) C.high

theorem project_free (target : C.bank w)
    (base : C.Before D) (full : Cluster.Full S D)
    (loan : Cost p C.high D.high) (allowed : p.Before w ∨ p=w) :
    ∃ f, Shift S D C p f := by
  let T := S.filter (fun x => x<D.low)
  have old : ∀ x∈T, x<D.high :=
    fun _ m => (Finset.mem_filter.mp m).2.trans D.span
  obtain ⟨g,h⟩ := contract old loan target allowed
  let f := Cluster.extend D C g
  have mem (x) (m : x∈S) (l : x<D.low) : x∈T := Finset.mem_filter.mpr ⟨m,l⟩
  have pre {x} (l : x<D.low) : f x=g x := Cluster.old _ _ _ l
  have endAt (i) : f (D.pos i)=C.pos i := Cluster.mark _ _ _ _
  have lo {x} (m : x∈S) (l : x<D.low) : f x<C.low :=
    (pre l).trans_lt (h.below _ (mem _ m l))
  refine ⟨f,?_,?_,?_,?_,fun _ m l => lo m l,?_,endAt,?_,?_⟩
  · intro x m y n l
    rcases full.parts n with lt|⟨j,rfl⟩
    · rw [pre lt,pre (l.trans lt)]
      exact h.strict _ (mem _ m (l.trans lt)) _ (mem _ n lt) l
    rw [endAt]
    rcases full.parts m with u|⟨i,rfl⟩
    · exact (lo m u).trans_le (C.first j)
    rw [endAt];exact C.strict (D.strict.lt_iff_lt.mp l)
  · intro x m
    rcases full.parts m with l|⟨i,rfl⟩
    · rw [pre l];exact h.down _ (mem _ m l)
    rw [endAt];exact (base.all i i).le
  · intro x a
    rw [pre (Name.before a (Name.above (C.span.trans base).le (Cost.left target))),h.pins _ a]
  · intro x m v
    rcases full.parts m with l|⟨i,rfl⟩
    · rw [pre l];exact h.active _ (mem _ m l) v
    rw [endAt];exact Name.above (C.first i) (Cost.left target)
  · intro x l
    rw [pre (l.trans (C.span.trans base)),h.fix _ l]
  · intro q x y t m n l v
    have left := v.lt.trans l
    have root := v.root.trans_lt left
    have eq : q.map f=q.map g := by rw [Fee.map,Fee.map,pre root]
    rw [eq,pre left,pre l]
    exact h.internal _ _ _ (mem _ t root) (mem _ m left) (mem _ n l) (l.trans D.span) v
  intro q x t m l u v
  have root := v.root.trans_lt l
  have eq : q.map f=q.map g := by rw [Fee.map,Fee.map,pre root]
  rw [eq,pre l,←h.endAt]
  exact h.last _ _ (mem _ t root) (mem _ m l) u v

theorem project (_input : D.bank w) (target : C.bank w)
    (base : C.Before D) (full : Cluster.Full S D)
    (loan : Cost p C.high D.high) (allowed : p.Before w ∨ p=w) :
    ∃ f, Shift S D C p f := project_free target base full loan allowed

#print axioms project
end YNext.Priced
