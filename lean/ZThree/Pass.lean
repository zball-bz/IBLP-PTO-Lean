import ZThree.GenericSpan

/-! Outgoing hot edges and their admissible partial maps. A
protected input already in the domain has a full initial map
because the domain is an initial segment. Actual countable
enumerations are kept as existence requirements at the target.
-/
namespace GapStudy.ThreeSort.Local.Obj.Branch
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T : Space D} {P a b c g h k x y z u w r t : Obj D}
    {v : Generic W K P} {j : Obj D → Obj D}

def ListedAt (a b : Obj D) := ∃ g, before g b ∧ Surjects (omegaObj D) (lowerSet a) g
def Held (a b g : Obj D) := before g b ∧ ListedAt a b

structure Pass (v : Generic W K P) (a u w g : Obj D) : Prop extends Segment a g where
  first : At g u w
  protects : ∀ ⦃x y⦄, At g x y → (u=x ∨ before u x) → v.position x →
    v.position y ∧ Held x y (trim x g)

structure Arrow (v : Generic W K P) (a b u w g : Obj D) : Prop extends Pass v a u w g where
  held : Held a b g

theorem ListedAt.up (h : ListedAt a b) (l : before b c) : ListedAt a c :=
  h.imp fun _ q => ⟨trans q.1 l,q.2⟩

theorem Held.up (h : Held a b g) (l : before b c) : Held a c g :=
  ⟨trans h.1 l,h.2.up l⟩

theorem Held.bound (h : Held a b g) (q : At g x y) : before y b := trans q.bounds.2 h.1

theorem Held.of_map (m : LocalMap S T j) (e : GraphOf (level S) j g) :
    Held (ordinal S) (ordinal T) g := by
  obtain ⟨_,a,b⟩ := m.graph
  obtain rfl := b.unique e
  obtain ⟨y,d,q⟩ := m.list
  exact ⟨(before_ordinal _ _).mpr a,y,(before_ordinal _ _).mpr d,
    by rw [lower_ordinal];exact q⟩

theorem Pass.next (h : Pass v a u w g) (e : At g x y) (l : u=x ∨ before u x) :
    Pass v a x y g := by
  refine ⟨h.toSegment,e,?_⟩
  intro z t p q m
  apply h.protects p _ m
  rcases l with rfl|l
  · exact q
  exact .inr (q.elim (fun r => r ▸ l) (trans l))

theorem Pass.lower (h : Pass v a u w g) (l : before u x) : Pass v x u w (trim x g) := by
  refine ⟨h.toSegment.cut x,at_trim.mpr ⟨l,h.first⟩,?_⟩
  intro z t p q m
  obtain ⟨j,r⟩ := at_trim.mp p
  rw [trim_twice j]
  exact h.protects r q m

theorem Pass.thin (h : Pass v a u w g) (l : before w b) : Pass v a u w (prune b g) := by
  refine ⟨h.toSegment.reduced _,at_prune.mpr ⟨l,h.first⟩,?_⟩
  intro z t p q m
  obtain ⟨j,r⟩ := at_prune.mp p
  rw [h.toSegment.agrees_below r j]
  exact h.protects r q m

theorem Arrow.piece (h : Arrow v a b u w g) (e : At g x y)
    (l : before u x) (k : v.position x) :
    v.position y ∧ Arrow v x y u w (trim x g) := by
  obtain ⟨p,q⟩ := h.protects e (.inr l) k
  exact ⟨p,h.toPass.lower l,q⟩

theorem Arrow.rebase (h : Arrow v a b u w g) (e : At g x y) (l : u=x ∨ before u x) :
    Arrow v a b x y g := ⟨h.toPass.next e l,h.held⟩

theorem Arrow.thin (d : Arrow v a (ordinal T) u w g) (l : before w h)
    (m : Inside T h) (t : Limit T) : Arrow v a (ordinal T) u w (prune h g) :=
  ⟨d.toPass.thin l,(before_ordinal _ _).mpr
    (prune_inside t m ((before_ordinal _ _).mp d.held.1)),d.held.2⟩

theorem Arrow.up (d : Arrow v a b u w g) (l : before b c) : Arrow v a c u w g :=
  ⟨d.toPass,d.held.up l⟩

#print axioms Pass.thin
#print axioms Arrow.piece
end GapStudy.ThreeSort.Local.Obj.Branch
