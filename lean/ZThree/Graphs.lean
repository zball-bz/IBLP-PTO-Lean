import ZThree.Powers

/-!
Clean function graphs and their coordinate form. Pair coding
guarantees that the set of graph entries is no larger than the
domain, without a choice principle.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a b g x y z : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X} {i j h : X → Obj D}

def GraphOf (a : Obj D) (f : Obj D → Obj D) (g : Obj D) :=
  ∀ z, mem z g ↔ ∃ i, mem i a ∧ z=pair i (f i)

def Typed (a b g : Obj D) := ∀ z, mem z g → ∃ x, mem x a ∧ ∃ y, mem y b ∧ z=pair x y

def Functional (a b g : Obj D) :=
  ∀ x, mem x a → ∀ y, mem y b → ∀ z, mem z b → At g x y → At g x z → y=z

def MapOn (a b g : Obj D) :=
  Typed a b g ∧ Functional a b g ∧ ∀ x, mem x a → ∃ y, mem y b ∧ At g x y

theorem GraphOf.read (p : GraphOf a f g) : At g x y ↔ mem x a ∧ f x=y := by
  refine (p _).trans ⟨?_,fun ⟨t,e⟩ => ⟨_,t,congrArg _ e.symm⟩⟩
  rintro ⟨i,t,l⟩
  obtain ⟨rfl,h⟩ := pair_injective l
  exact ⟨t,h.symm⟩

theorem GraphOf.mapOn (p : GraphOf a f g) (h : ∀ x, mem x a → mem (f x) b) :
    MapOn a b g := by
  refine ⟨?_,fun _ _ _ _ _ _ e l => (p.read.mp e).2.symm.trans (p.read.mp l).2,
    fun _ m => ⟨_,h _ m,p.read.mpr ⟨m,rfl⟩⟩⟩
  intro z m
  obtain ⟨x,t,rfl⟩ := (p _).mp m
  exact ⟨x,t,_,h _ t,rfl⟩

theorem GraphOf.unique {t : Obj D} (p : GraphOf a f g) (q : GraphOf a f t) : g=t :=
  extensional fun _ => (p _).trans (q _).symm

theorem SetMap.clean (p : SetMap W a f) (v : W.has a) :
    ∃ g, W.has g ∧ GraphOf a f g := by
  obtain ⟨t,u,k⟩ := p
  let P := fun z => ∃ i, mem i a ∧ ∃ y, before y t ∧ z=pair i y
  have d : Predicate W P := by
    intro X τ z h
    refine exMember (Mark.const v) ?_
    intro Y υ π m i q
    refine exEarlier (Mark.const u) ?_
    intro Z κ ρ n y r
    exact ((m.trans n).mark h).pair (n.mark q) r
  obtain ⟨g,l,e⟩ := d.sep u
  refine ⟨_,l,fun z => (e _).trans ⟨?_,?_⟩⟩
  · rintro ⟨m,i,q,y,_,rfl⟩
    obtain rfl := ((k _ _).mp m).2
    exact ⟨_,q,rfl⟩
  rintro ⟨i,q,rfl⟩
  have w := (k _ _).mpr ⟨q,rfl⟩
  exact ⟨w,_,q,_,w.bounds.2,rfl⟩

theorem Typed.read (p : Typed a b g) (m : At g x y) : mem x a ∧ mem y b := by
  obtain ⟨i,k,j,l,t⟩ := p _ m
  obtain ⟨rfl,rfl⟩ := pair_injective t
  exact ⟨k,l⟩

theorem MapOn.resolve (p : MapOn a b g) (v : W.has g) :
    ∃ f, SetMap W a f ∧ GraphOf a f g ∧ ∀ x, mem x a → mem (f x) b := by
  have u (x) (h : mem x a) : HasRow g x := by
    obtain ⟨_,_,t⟩ := p.2.2 x h
    exact t.row
  obtain ⟨f,t,k⟩ := realize_map v u (fun _ _ m => (p.1.read m).1)
    (fun _ _ _ m n => p.2.1 _ (p.1.read m).1 _ (p.1.read m).2 _ (p.1.read n).2 m n)
  refine ⟨f,t,fun z => ⟨?_,?_⟩,fun _ h => (p.1.read ((k _ _).mpr ⟨h,rfl⟩)).2⟩
  · intro m
    obtain ⟨x,h,y,_,rfl⟩ := p.1 z m
    obtain rfl := ((k _ _).mp m).2
    exact ⟨_,h,rfl⟩
  rintro ⟨i,l,rfl⟩
  exact (k _ _).mpr ⟨l,rfl⟩

theorem MapOn.cover (p : MapOn a b g) (d : W.has a) (v : W.has g) : Covers W a g := by
  let R := fun i z => ∃ y, before y g ∧ z=pair i y
  have l : Link W R := by
    intro X τ i z t u
    refine exEarlier (Mark.const v) ?_
    intro Y υ π m y h
    exact (m.mark u).pair (m.mark t) h
  refine l.covers d v ?_ ?_
  · intro z m
    obtain ⟨i,t,y,_,rfl⟩ := p.1 _ m
    exact ⟨_,t,_,(At.bounds m).2,rfl⟩
  rintro i h z m w n ⟨x,_,rfl⟩ ⟨y,_,rfl⟩
  exact congrArg _ (p.2.1 _ h _ (p.1.read m).2 _ (p.1.read n).2 m n)

#print axioms MapOn.resolve
#print axioms MapOn.cover
end GapStudy.ThreeSort.Local.Obj
