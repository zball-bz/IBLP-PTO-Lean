import ZThree.Shadow

/-! Complete the interval of low bits by importing the already
fixed decisions above the first uncountable ordinal. The top of
the smaller hull is separately declared a position. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A B L : Space D} {P p q t r x a : Obj D} {f : Obj D → Obj D}
    {J : Obj D → Obj D → Prop}

theorem Position.ordinal (h : Position W K x p) : Ordinal x := by
  rcases h with (rfl|v)|⟨_,v,_⟩
  · exact ordinal_ord _
  · exact v.1.1
  exact v.1.1

structure Synchronizes (W : Scope D) (K A B L : Space D) (P t : Obj D) (f : Obj D → Obj D)
    (q r : Obj D) : Prop extends AlignedHull W K A B L P t f q where
  extension : Stronger P q r
  cutoff : domain r = adj (Obj.ordinal B) (Obj.ordinal B)
  top : Position W K (Obj.ordinal B) r
  positions : ∀ x, mem x t → (Position W K x r ↔ Position W K (f x) r)

theorem AlignedHull.synchronize (h : AlignedHull W K A B L P t f q) (d : Forcing W K P) :
    ∃ r, Synchronizes W K A B L P t f q r := by
  obtain ⟨b,w,j⟩ := h.shadow d
  have m := ordinal_lt.mpr h.smallB
  have v := d.data.toWorking.succ_lt m
  have k : Sub (domain q) (adj (Obj.ordinal B) (Obj.ordinal B)) := by
    rw [h.length]
    exact fun _ t => (mem_adj _ _ _).mpr (.inl ((ordinal_ord _).1 _ (ordinal_lt.mpr h.ltB) _ t))
  obtain ⟨r,u,c,l,e⟩ := d.lengthen h.valid v k (Scope.adj w h.upper)
  have z : ¬mem (Obj.ordinal B) (domain q) := by
    rw [h.length,ordinal_lt]
    exact fun n => h.ltB.2 n.1
  have y : Position W K (Obj.ordinal B) r := by
    refine (position_low m).mpr ⟨⟨(limit_iff _).mpr h.limitB,?_⟩,?_⟩
    · exact ordinal_lt.mpr (Height.Lt.trans h.highL h.ltB)
    exact (e _ (self_adj _) z).mpr ((mem_adj _ _ _).mpr (.inr rfl))
  refine ⟨r,h,⟨u,c⟩,l,y,?_⟩
  intro x a
  by_cases n : mem x (Obj.ordinal K)
  · rw [h.fixed d.data.first.1 a ((mem_ordinal _ _).mp n).1]
  by_cases o : Ordinal (f x)
  · have i := h.mapped_inside a o
    have b' : ¬mem (f x) (domain q) := by rw [h.length];exact h.outside_delta a n
    have p := e _ ((mem_adj _ _ _).mpr (.inl i)) b'
    have g : f x ≠ Obj.ordinal B := fun v => no_self _ (v ▸ i)
    rw [mem_adj,or_iff_left g,j _ a o] at p
    rw [position_high n,position_low (h.mapped_small a o),p]
    exact (and_iff_right_of_imp fun t => h.allowed_image d a t).symm
  exact iff_of_false (fun p => o ((h.image_ordinal a).mpr p.ordinal)) (fun p => o p.ordinal)

theorem Synchronizes.decided (h : Synchronizes W K A B L P t f q r) (d : Forcing W K P)
    (a : mem x t) {p : Obj D} (k : Stronger P r p) :
    Position W K x p ↔ Position W K (f x) r := by
  rw [←h.positions x a]
  by_cases m : mem x (Obj.ordinal K)
  · have y := (fixed_ordinal d.data.first.1 h.full h.toCondensed h.kappa h.delta).mpr ⟨a,m⟩
    have t := (ordinal_ord _).1 _ (ordinal_lt.mpr h.ltB) _ y
    exact d.position_decided k.1 k.2 (by rw [h.cutoff];exact (mem_adj _ _ _).mpr (.inl t))
  rw [position_high m,position_high m]

theorem Forcing.synchronize (d : Forcing W K P) (u : W.has (Obj.ordinal A))
    (l : High W K (Obj.ordinal A)) (e : Achievable W (level A) (omegaObj D) P J)
    (w : W.has a) (m : Sub a (level A)) (b : Countable W a) (k : mem p P) :
    ∃ B L t f q r, Synchronizes W K A B L P t f q r ∧ Sub a t ∧ Sub p q ∧ J t q := by
  obtain ⟨B,L,t,f,q,C,a,c,b⟩ := d.aligned u l e w m b k
  obtain ⟨r,h⟩ := C.synchronize d
  exact ⟨B,L,t,f,q,r,h,a,c,b⟩

#print axioms Forcing.synchronize
#print axioms Synchronizes.decided
end GapStudy.ThreeSort.Local.Obj
