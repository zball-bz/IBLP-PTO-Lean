import YNext.Slots

/-! Stretching an arbitrary literal path at one specified edge. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {X Y : Diagram} {k : Block} {r : Line} {f g F G : ℕ → ℕ}
variable {a b c d e h i j l m n p q t u v x y z : ℕ}


theorem road_of (w : Track X f n) (lo : i<j) (hi : j≤n) :
    ∃ l, Road X (f i) l (f j) ∧ l.length=j-i-1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := w.edge j hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lo) with rfl|u
    · exact ⟨[],.last a,by simp⟩
    obtain ⟨l,e,r⟩ := ih u (by omega)
    exact ⟨_,.more e a,by rw [List.length_append,List.length_singleton];omega⟩

theorem point_of (w : Track X f n) (lo : i<j) (hi : j≤n) :
    (inner X (f i) (f j)).length=j-i-1 ∧
      ∀ t, i+t≤j → pathAt (f i) (inner X (f i) (f j)) (f j) t=f (i+t) := by
  obtain ⟨l,a,b⟩ := road_of w lo hi
  rw [inner,a.inside_eq le_rfl]
  refine ⟨b,?_⟩
  intro t s
  have t' : Track X (pathAt (f i) l (f j)) (l.length+1) :=
    ⟨fun _ lt => a.each (Nat.le_of_lt_succ lt)⟩
  exact t'.align (w.slice hi) pathEnd (by omega) s (by omega)

structure Stretch (k : Block) (f F : ℕ → ℕ) (a d n : ℕ) : Prop where
  pos : 0<a
  data : Track (out k) F (liftAt a d n)
  mark : ∀ i, i≤n → F (liftAt a d i)=k.φ (f i)

/-- A target receives the new points immediately after the old image,
in order of their physical row numbers. -/
def Aligned (k : Block) (f F : ℕ → ℕ) (a d n : ℕ) : Prop :=
  ∀ i, i≤n → ∀ j, j≤more a d i → F (liftAt a d i+j)=k.φ (f i)+j

namespace Stretch
variable (s : Stretch k f F a d n)
include s

theorem slice (h : i≤n) : Stretch k f F a d i :=
  ⟨s.pos,s.data.slice (lift_le h),fun _ l => s.mark _ (l.trans h)⟩

theorem inner_len (l : i<n) :
    (inner (out k) (k.φ (f i)) (k.φ (f (i+1)))).length=more a d i := by
  rw [←s.mark _ l.le,←s.mark _ l]
  have h := (point_of s.data (lift_strict (Nat.lt_succ_self i)) (lift_le l)).1
  rw [h,lift_step];omega

theorem inner_val (l : i<n) (q : j≤more a d i+1) :
    pathAt (k.φ (f i)) (inner (out k) (k.φ (f i)) (k.φ (f (i+1)))) (k.φ (f (i+1))) j =
    F (liftAt a d i+j) := by
  rw [←s.mark _ l.le,←s.mark _ l]
  have h := (point_of s.data (lift_strict (Nat.lt_succ_self i)) (lift_le l)).2
  exact h _ (by rw [lift_step];omega)

end Stretch

theorem aligned_insert (p : 0<a) : Aligned k f (insert a d (k.φ ∘ f)) a d n :=
  fun _ _ _ l => insert_value p l

theorem aligned_skip (h : Together m n t d e)
    (b : Aligned k g G (B t) (2*e) (skip m n l)) :
    Aligned k (g ∘ skip m n) (G ∘ skip (m+d) (n+e)) (B t) (2*d) l := by
  intro i u j q
  obtain ⟨p,w⟩ := h.space q
  simp only [Function.comp_apply,p]
  exact b _ (lift_le u) j w

theorem track_insert (a0 : 0<a)
    (h : ∀ i, i<n → Inserted (out k) (k.φ (f i)) (more a d i) (k.φ (f (i+1)))) :
    Stretch k f (insert a d (k.φ ∘ f)) a d n := by
  refine ⟨a0,⟨?_⟩,fun _ _ => insert_base a0 _ _ _⟩
  intro t l
  obtain ⟨i,j,q,e,rfl⟩ := locate a0 l
  rw [insert_value a0 e]
  rcases e.eq_or_lt with rfl|lt
  · rw [←lift_step,insert_base a0]
    exact (h i q).last
  rw [Nat.add_assoc,insert_value a0 lt]
  exact (h i q).track.edge _ lt

/-- A column whose specified positions are all copied into the high
region. No index or height bound is imposed here. -/
theorem stretch_high (h : AtBlock k) (a0 : 0<a) (w : Track k.X f n)
    (b : ∀ i, i<n → k.P≤f (i+1) ∧ f (i+1)<k.X.length)
    (rate : ∀ i, i<n → width k (f (i+1))=more a d i) :
    Stretch k f (insert a d (k.φ ∘ f)) a d n := by
  apply track_insert a0
  intro i l
  rw [←rate i l]
  exact Exact.inserted_edge h (b i l).1 (b i l).2 (w.edge i l)

end YNext.Band
