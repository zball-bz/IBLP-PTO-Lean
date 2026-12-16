import YNext.TreeFrame

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G : Frame} {x y z : Fin F.width} {a b c α β : Row} {d j i K L : ℕ}

def LastRow (F : Frame) (d : Nat) (x : Fin F.width) (a : Row) :=
  Occurs F x a ∧ ∀ b, Occurs F x b → b<Row.bump a d → b≤a

theorem end_below (p : Occurs F x a) (h : a<β) :
    ∃ t, Occurs F x t ∧ a≤t ∧ t<β ∧ ∀ w, Occurs F x w → w<β → w≤t := by
  let S := (F.leaves x.val).filter (·<β)
  have e : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨p,h⟩⟩
  obtain ⟨v,m,q⟩ := S.exists_max_image id e
  obtain ⟨r,t⟩ := Finset.mem_filter.mp m
  exact ⟨v,r,q a (Finset.mem_filter.mpr ⟨p,h⟩),t,
    fun w u g => q w (Finset.mem_filter.mpr ⟨u,g⟩)⟩

theorem Path.suffix (h : Path F β x z) (q : Path F β y z) (n : F.Normal) (l : x<y) :
    Path F β x y := by
  obtain ⟨u,d,m,e⟩ := q.src
  obtain ⟨t,v,_,b,p⟩ := end_below m ((Row.lt_bump u d).trans_eq e)
  refine ⟨n,h.src,h.low,fun w t' g => (n.common (h.each w t' g) (q.each t v b) l ?_).1⟩
  intro a r f
  exact g.trans_le (le_of_not_gt fun b => f.not_ge (p a r b))

theorem LastRow.occurs (h : LastRow F d x a) : Occurs F x a := h.1

theorem LastRow.lower (h : LastRow F d x a) (l : j ≤ d) : LastRow F j x a :=
  ⟨h.1,fun _ t v => h.2 _ t (v.trans_le (Row.bump_mono_exponent a l))⟩

theorem LastRow.unique (h : LastRow F d x a) (k : LastRow F d x b)
    (_o : F.Ordered) (s : Row.bump a d=Row.bump b d) : a=b :=
  le_antisymm (k.2 a h.1 ((Row.lt_bump a d).trans_eq s))
    (h.2 b k.1 ((Row.lt_bump b d).trans_eq s.symm))

theorem LastRow.peak (h : LastRow F (d+1) x a) (_o : F.Ordered) : Peak F d x a := by
  refine ⟨h.1,fun b t p => p.symm.coeff_le (h.2 b t ?_)⟩
  have s : Row.jump a b≤d+1 := Row.jump_le_iff.mpr (fun i h => p i h)
  rw [Row.bump_eq_of_jump_le s]
  exact Row.lt_bump _ _

theorem Peak.finish (h : Peak F d x a) (_n : F.Normal) :
    ∃ b, LastRow F (d+1) x b ∧ Row.bump b d=Row.bump a d := by
  obtain ⟨v,e,le,g,p⟩ := end_below h.occurs (Row.lt_bump _ (d+1))
  have j := Row.jump_le_of_lt_bump le g
  have s : Stem d a v := fun i hi => Row.jump_le_iff.mp j i hi
  have l := h.max _ e s
  rw [Row.bump_eq_of_jump_le j] at p
  exact ⟨v,⟨e,p⟩,s.symm.bump_eq (le_antisymm l (s.coeff_le le))⟩

theorem LastRow.of_ready (_n : F.Normal) (h : Ready F (Row.bump a d) x) :
    ∃ b, LastRow F d x b ∧ Row.bump b d=Row.bump a d := by
  obtain ⟨t,e,m,p⟩ := h
  obtain rfl := bump_degree p
  obtain ⟨b,s,l,u,v⟩ := end_below m (Row.lt_bump _ e)
  have eq := Row.bump_eq_of_jump_le (Row.jump_le_of_lt_bump l u)
  rw [eq] at v
  exact ⟨b,⟨s,v⟩,eq.symm.trans p⟩

theorem Peak.missing (p : Peak F d x a) : ¬ Occurs F x (Row.bump a d) := by
  intro h
  have e := p.max _ h (stem_bump _ _).symm
  rw [Row.coeff_bump_at] at e
  omega

#print axioms LastRow.of_ready
#print axioms Peak.finish
end
end YNext.TreeBook
