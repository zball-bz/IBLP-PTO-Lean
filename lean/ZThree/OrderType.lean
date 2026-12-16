import ZThree.SetMap

/-! The range of a collapse of a linear well-order is its internal
ordinal type. The range, the isomorphism and its graph all belong to
the working universe. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} {W : Scope D}
    {a b x y z : Obj D} {R : Obj D → Obj D → Prop}
    {f : Obj D → Obj D} {r : ℕ}

def TransOn (a : Obj D) (R : Obj D → Obj D → Prop) :=
  ∀ x y z, mem x a → mem y a → mem z a → R x y → R y z → R x z

def TotalOn (a : Obj D) (R : Obj D → Obj D → Prop) :=
  ∀ x y, mem x a → mem y a → R x y ∨ x=y ∨ R y x

theorem Collapses.transitive (h : Collapses a R f) (p : TransOn a R) (m : mem x a) :
    Trans (f x) := by
  intro y v z n
  obtain ⟨i,u,k,rfl⟩ := (h _ m _).mp v
  obtain ⟨j,w,l,rfl⟩ := (h _ u _).mp n
  exact h.image w m (p _ _ _ w u m l k)

theorem Collapses.ordinal (h : Collapses a R f) (p : TransOn a R) (m : mem x a) :
    Ordinal (f x) := by
  refine ⟨h.transitive p m,?_⟩
  intro y l
  obtain ⟨i,u,_,rfl⟩ := (h _ m _).mp l
  exact h.transitive p u

theorem Collapses.range_ord (h : Collapses a R f) (p : TransOn a R) (q : RangeOf f a b) :
    Ordinal b := by
  constructor
  · intro x m y n
    obtain ⟨i,u,rfl⟩ := (q _).mp m
    obtain ⟨j,w,_,rfl⟩ := (h _ u _).mp n
    exact (q _).mpr ⟨_,w,rfl⟩
  intro x m
  obtain ⟨i,u,rfl⟩ := (q _).mp m
  exact h.transitive p u

theorem Collapses.inj (h : Collapses a R f) (t : TotalOn a R)
    (m : mem x a) (n : mem y a) (e : f x=f y) : x=y := by
  rcases t x y m n with u|u|u
  · exact (no_self _ (e ▸ h.image m n u)).elim
  · exact u
  exact (no_self _ (e ▸ h.image n m u)).elim

theorem Collapses.compare (h : Collapses a R f) (t : TotalOn a R)
    (m : mem x a) (n : mem y a) : mem (f x) (f y) ↔ R x y := by
  refine ⟨fun l => ?_,h.image m n⟩
  obtain ⟨i,u,k,e⟩ := (h _ n _).mp l
  exact h.inj t u m e ▸ k

variable [Adequate D]
theorem order_type (s : Schemas W (r+1)) (u : W.has a)
    (d : LocalRelation W R) (w : Well W a R) (p : TransOn a R) :
    ∃ T : Space D, W.has (ordinal T) ∧ ∃ f, SetMap W a f ∧
      Collapses a R f ∧ RangeOf f a (ordinal T) := by
  obtain ⟨f,h,k⟩ := collapse s u d w
  obtain ⟨b,m,q⟩ := h.range u
  obtain ⟨T,rfl⟩ := all_ordinals (k.range_ord p q)
  exact ⟨_,m,f,h,k,q⟩

theorem canonical_type (s : Schemas W (r+1)) (u : W.has a) :
    ∃ T : Space D, W.has (ordinal T) ∧ ∃ f, SetMap W a f ∧
      Collapses a before f ∧ RangeOf f a (ordinal T) :=
  order_type s u (fun _ _ _ _ x y => Plain.before x y) (well_before u)
    (fun _ _ _ _ _ _ => trans)

#print axioms order_type
#print axioms canonical_type
end GapStudy.ThreeSort.Local.Obj
