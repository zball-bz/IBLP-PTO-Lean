import ZThree.Relabel

/-! A matching between preceding stages induces a matching of all
requests and preserves the global order on requests. -/
namespace GapStudy.ThreeSort.Local
open Function
open View Production
variable {M : Model} {B : Alphabet M} {S T A D : View M}
    {x y z u v w : M.R} {R W : M.R → M.R → Prop}

structure Match (S T A D : View M) (R W : M.R → M.R → Prop) : Prop
    extends Onto A.has D.has W where
  edge : ∀ x y z w, R x y → W z w → (A.mem x z ↔ D.mem y w)
  order : ∀ x y z w, W x y → W z w → (A.lt x z ↔ D.lt y w)

namespace Match

theorem reverse (m : Match S T A D R W) : Match T S D A (flip R) (flip W) where
  toOnto := m.toOnto.reverse
  edge _ _ _ _ p q := (m.edge _ _ _ _ p q).symm
  order _ _ _ _ p q := (m.order _ _ _ _ p q).symm

end Match

namespace Program

theorem menu_map (p : List Clause) (h : View.Iso S T R)
    (s : View.Good B S) (t : View.Good B T) :
    Match S T (run B p S) (run B p T) R (Rename B S T R) := by
  have f := arg_onto B h
  constructor
  · constructor
    · rintro _ _ ⟨i,x,y,u,v,rfl,rfl,a,b⟩
      exact (legal p).mpr ⟨f.left _ _ a,f.left _ _ b⟩
    · rintro _ _ ⟨i,x,y,u,v,rfl,rfl,a,b⟩
      exact (legal p).mpr ⟨f.right _ _ a,f.right _ _ b⟩
    · intro q a
      obtain ⟨i,x,y,rfl,c,d⟩ := unfold_label a
      obtain ⟨u,m⟩ := f.forth _ c
      obtain ⟨v,n⟩ := f.forth _ d
      exact ⟨_,i,x,y,u,v,rfl,rfl,m,n⟩
    · intro q a
      obtain ⟨i,x,y,rfl,c,d⟩ := unfold_label a
      obtain ⟨u,m⟩ := f.back _ c
      obtain ⟨v,n⟩ := f.back _ d
      exact ⟨_,i,u,v,x,y,rfl,rfl,m,n⟩
    · rintro _ _ _ _ ⟨i,x,y,u,v,rfl,rfl,a,b⟩ ⟨j,x',y',u',v',rfl,rfl,c,d⟩
      constructor
      · intro r
        obtain ⟨rfl,rfl,rfl⟩ := label_unique r
        rw [f.single a c,f.single b d]
      intro r
      obtain ⟨rfl,rfl,rfl⟩ := label_unique r
      rw [f.inject a c,f.inject b d]
  · rintro z w _ _ m ⟨i,x,y,u,v,rfl,rfl,a,b⟩
    rw [entry ((legal p).mpr ⟨f.left _ _ a,f.left _ _ b⟩),
      entry ((legal p).mpr ⟨f.right _ _ a,f.right _ _ b⟩)]
    exact and_congr (iff_of_true (h.left _ _ m) (h.right _ _ m)) (fire_eq h p B a b m i)
  rintro _ _ _ _ ⟨i,x,y,u,v,rfl,rfl,a,b⟩ ⟨j,x',y',u',v',rfl,rfl,c,d⟩
  rw [order,order,arg_order h s t a c,arg_order h s t b d,f.equiv _ _ _ _ a c]

end Program

namespace Match
theorem old_new (h : View.Iso S T R) (m : Match S T A D R W)
    (s : View.Good B S) (t : View.Good B T) (a : Ready B S A) (d : Ready B T D)
    (p : R x u) (q : W y v) :
    EqualRow S A x y ↔ EqualRow T D u v := by
  constructor
  · intro l z
    by_cases r : T.has z
    · obtain ⟨w,b⟩ := h.back _ r
      exact (h.edge _ _ _ _ b p).symm.trans ((l _).trans (m.edge _ _ _ _ b q))
    exact iff_of_false (fun e => r (t.bound _ _ e).1) (fun e => r (d.bound _ _ e).1)
  intro l z
  by_cases r : S.has z
  · obtain ⟨w,b⟩ := h.forth _ r
    exact (h.edge _ _ _ _ b p).trans ((l _).trans (m.edge _ _ _ _ b q).symm)
  exact iff_of_false (fun e => r (s.bound _ _ e).1) (fun e => r (a.bound _ _ e).1)

theorem new_new (h : View.Iso S T R) (m : Match S T A D R W)
    (a : Ready B S A) (d : Ready B T D) (p : W x u) (q : W y v) :
    EqualRow A A x y ↔ EqualRow D D u v := by
  constructor
  · intro l z
    by_cases r : T.has z
    · obtain ⟨w,b⟩ := h.back _ r
      exact (m.edge _ _ _ _ b p).symm.trans ((l _).trans (m.edge _ _ _ _ b q))
    exact iff_of_false (fun e => r (d.bound _ _ e).1) (fun e => r (d.bound _ _ e).1)
  intro l z
  by_cases r : S.has z
  · obtain ⟨w,b⟩ := h.forth _ r
    exact (m.edge _ _ _ _ b p).trans ((l _).trans (m.edge _ _ _ _ b q).symm)
  exact iff_of_false (fun e => r (a.bound _ _ e).1) (fun e => r (a.bound _ _ e).1)

theorem fresh (h : View.Iso S T R) (m : Match S T A D R W)
    (s : View.Good B S) (t : View.Good B T) (a : Ready B S A) (d : Ready B T D)
    (p : W x u) (q : Fresh S A x) : Fresh T D u := by
  refine ⟨m.right _ _ p,?_,?_⟩
  · intro v b l
    obtain ⟨y,r⟩ := h.back _ b
    exact q.2.1 _ (h.left _ _ r) ((m.old_new h s t a d r p).mpr l)
  intro v b r l
  obtain ⟨y,k⟩ := m.back _ b
  exact q.2.2 _ (m.left _ _ k) ((m.order _ _ _ _ k p).mpr r)
    ((m.new_new h a d k p).mpr l)

#print axioms Program.menu_map
#print axioms fresh
end Match
end GapStudy.ThreeSort.Local
