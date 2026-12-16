import ZThree.FiberIso

/-! The stratum induction uses a bounded test on the supplied
collapse graph. All target elements quantified in the surjectivity
test already belong to the stage indexed by the ordinal range.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B : Space D} {t g b i j a : Obj D} {f : Obj D → Obj D}

def FiberCheck (t g b i j : Obj D) :=
  (∀ x, mem x t → AtBirth i x → ∀ y, before y g → At g x y → AtBirth j y) ∧
  (∀ y, mem y b → AtBirth j y → ∃ x, mem x t ∧ AtBirth i x ∧ At g x y) ∧
  ∀ x, mem x t → AtBirth i x → ∀ y, mem y t → AtBirth i y →
    ∀ u, before u g → ∀ v, before v g → At g x u → At g y v → (before u v ↔ before x y)

theorem fiber_check_iff (e : ∀ x y, At g x y ↔ mem x t ∧ f x=y)
    (m : mem j (ordinal B)) : FiberCheck t g (level B) i j ↔ Fiber t f i j := by
  constructor
  · rintro ⟨a,b,c⟩
    constructor
    · intro x p h
      have u := (e _ _).mpr ⟨p,rfl⟩
      exact a _ p h _ u.bounds.2 u
    constructor
    · intro y h
      have q := (before_ordinal _ _).mp ((h.member (ordinal_ord B)).mpr m)
      obtain ⟨x,p,r,k⟩ := b _ ((mem_level _ _).mpr q) h
      exact ⟨x,p,r,((e _ _).mp k).2⟩
    intro x p r y q s
    have u := (e _ _).mpr ⟨p,rfl⟩
    have v := (e _ _).mpr ⟨q,rfl⟩
    exact c _ p r _ q s _ u.bounds.2 _ v.bounds.2 u v
  rintro ⟨a,b,c⟩
  constructor
  · intro x p h y _ k
    obtain rfl := ((e _ _).mp k).2
    exact a _ p h
  constructor
  · intro y _ h
    obtain ⟨x,p,r,w⟩ := b _ h
    exact ⟨_,p,r,(e _ _).mpr ⟨p,w⟩⟩
  intro x p r y q s u _ v _ l k
  obtain rfl := ((e _ _).mp l).2
  obtain rfl := ((e _ _).mp k).2
  exact c _ p r _ q s

theorem fiber_test (u : W.has t) (v : W.has g) (w : W.has b) :
    Link W (FiberCheck t g b) := by
  intro X τ i j p q
  refine Fast.and (allMember (Mark.const u) ?_) (Fast.and (allMember (Mark.const w) ?_)
    (allMember (Mark.const u) ?_))
  · intro Y υ π m x h
    refine (birth_low.link (m.mark p) h).imp (allEarlier (Mark.const v) ?_)
    intro Z κ ρ n y d
    exact ((Mark.const v).entry (n.mark h) d).imp
      (birth_low.link ((m.trans n).mark q) d)
  · intro Y υ π m y k
    refine (birth_low.link (m.mark q) k).imp (exMember (Mark.const u) ?_)
    intro Z κ ρ n x h
    exact (birth_low.link ((m.trans n).mark p) h).and ((Mark.const v).entry h (n.mark k))
  intro Y υ π m x h
  refine (birth_low.link (m.mark p) h).imp (allMember (Mark.const u) ?_)
  intro Z κ ρ n y k
  refine (birth_low.link ((m.trans n).mark p) k).imp (allEarlier (Mark.const v) ?_)
  intro I ξ σ r a l
  refine allEarlier (Mark.const v) ?_
  intro J ζ δ s b d
  have x' := (n.trans (r.trans s)).mark h
  have y' := (r.trans s).mark k
  have a' := s.mark l
  exact ((Mark.const v).entry x' a').imp (((Mark.const v).entry y' d).imp
    ((a'.before d).iff (x'.before y')))

theorem Collapse.fibers (C : Collapse W A t f) (p : W.has (Obj.ordinal B))
    (e : Cone t f A B) : ∀ x, mem x t → Ordinal x → Fiber t f x (f x) := by
  obtain ⟨a,h,k⟩ := C.ordinals
  obtain ⟨g,v,l⟩ := C.graph
  let P := fun i => ∃ j, before j g ∧ At g i j ∧ FiberCheck t g (level B) i j
  have d : Predicate W P := by
    intro X τ i m
    refine exEarlier (Mark.const v) ?_
    intro Y υ π n j s
    exact ((Mark.const v).entry (n.mark m) s).and
      (fiber_test C.dom v (Scope.lower_level p) (n.mark m) s)
  have r : Slice W a (fun x => Fiber t f x (f x)) := by
    refine (d.sep h).congr ?_
    intro x b
    obtain ⟨u,o⟩ := (k _).mp b
    have y := e.image u ((mem_ordinal _ _).mpr ⟨C.inside u,o⟩)
    have z := (l _ _).mpr ⟨u,rfl⟩
    constructor
    · rintro ⟨j,_,w,t⟩
      obtain rfl := ((l _ _).mp w).2
      exact (fiber_check_iff l y).mp t
    exact fun q => ⟨_,z.bounds.2,z,(fiber_check_iff l y).mpr q⟩
  intro x m o
  refine (well_mem h).induct h r ?_ x ((k _).mpr ⟨m,o⟩)
  intro i u ih
  obtain ⟨v,l⟩ := (k _).mp u
  exact C.inductive_fiber v l fun _ n p => ih _ ((k _).mpr ⟨n,member_ord l p⟩) p

#print axioms Collapse.fibers
end GapStudy.ThreeSort.Local.Obj
