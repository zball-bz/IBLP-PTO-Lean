import ZThree.Leap

/-! The chain is a single set in the working scope. In addition
to strict growth we record the location of an enumeration of every
earlier stage. -/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S : Space D} {a b c g h i u z : Obj D} {r : ℕ}

theorem above_local (K : Space D) (o : Ordinal a) (d : mem i a)
    (l : Align a mem i g h) (b y : Obj D) :
    Above K b g i y ↔ Above K b h i y := by
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro p j k u _ t
    have v := (l _ (o.1 _ d _ k) k _).mpr t
    exact p _ k _ v.bounds.2 v
  intro p j k u _ t
  have v := (l _ (o.1 _ d _ k) k _).mp t
  exact p _ k _ v.bounds.2 v

theorem leap_equations (p : Prepared W (r+1) K) (t : W.has a) (o : Ordinal a)
    (u : W.has b) (q : Ordinal b) : Equations W a mem (Leap K b) := by
  have k := Scope.lower_level p.first.1
  refine ⟨t,fun _ _ _ _ x y => Plain.mem x y,well_mem t,
    fun _ _ _ _ _ g i y => (leap_plain k u g i y).grade _ _,?_,?_,?_⟩
  · intro g h i y _ _ m _ l
    have e : Above K b g i=Above K b h i :=
      funext fun _ => propext (above_local K o m l _ _)
    unfold Leap
    rw [e]
  · exact fun _ _ _ _ _ _ _ _ f g => First.unique f g
  intro g i d s m _
  have w : ∀ j y, At g j y → Ordinal y := fun _ _ l => (s.read l).2.2.1.1
  have v : Predicate W (Above K b g i) :=
    fun y => (above_plain k u (Mark.const d) (Mark.const (Scope.down t m)) y).fast
  exact first_in v (exists_above p u q d w _)

structure Chain (W : Scope D) (K : Space D) (a b : Obj D) (f : Obj D → Obj D) : Prop where
  graph : SetMap W a f
  ord : ∀ i, mem i a → Ordinal (f i)
  base : ∀ i, mem i a → Raises K b (f i)
  step : ∀ i j, mem i a → mem j a → mem i j → Raises K (f i) (f j)

theorem chain (p : Prepared W (r+1) K) (t : W.has a) (o : Ordinal a)
    (u : W.has b) (q : Ordinal b) : ∃ f, Chain W K a b f := by
  have e := leap_equations p t o u q
  obtain ⟨g,d,h,k⟩ := e.solve p.schemas
  obtain ⟨f,w,l⟩ := realize_map d k (fun _ _ z => (h.read z).1)
    (fun _ _ _ m n => e.agree d d h h m n)
  have c (i) (m : mem i a) := (h.read ((l _ _).mpr ⟨m,rfl⟩)).2.2.1
  refine ⟨f,w,fun _ m => (c _ m).1,fun _ m => (c _ m).2.1,?_⟩
  intro i j m n r
  have s := (l _ _).mpr ⟨m,rfl⟩
  exact (c _ n).2.2 _ r _ s.bounds.2 s

#print axioms chain
end GapStudy.ThreeSort.Local.Obj
