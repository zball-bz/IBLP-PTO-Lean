import ZThree.SkolemOp

/-! Four closure requirements suffice to turn the set of successful
values into an entire stage. Every set has an enumeration in the
working scope; evaluation, canonical predecessor sets, and upper
ordinal bounds then enforce transitivity and coverage.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {r : ℕ} {a μ t : Obj D}

def CleanEnumeration (μ a g : Obj D) := Typed μ a g ∧ Onto μ a g

def Access (p y : Obj D) := ∃ g, before g p ∧ ∃ i, before i p ∧ p=pair g i ∧ At g i y
def Over (x y : Obj D) := Ordinal y ∧ before x y

theorem access_test : LocalRelation W (@Access M D _) := by
  intro X τ x y p q
  refine Plain.existsPart true p ?_
  intro Y υ π m g h
  refine Plain.existsPart true (m.pull p) ?_
  intro Z κ ρ n i k
  let w := m.trans n
  exact (Plain.pair (w.pull p) (n.pull h) k).and (Plain.entry (n.pull h) k (w.pull q))

theorem access_pair {g i y : Obj D} : Access (pair g i) y ↔ At g i y := by
  refine ⟨?_,fun h => ⟨_,(before_pair _ _).1,_,(before_pair _ _).2,rfl,h⟩⟩
  rintro ⟨u,_,v,_,e,h⟩
  obtain ⟨rfl,rfl⟩ := pair_injective e
  exact h

theorem cover_test (p : W.has μ) : LocalRelation W (CleanEnumeration μ) :=
  fun _ _ _ _ x y => (typed_plain (Mark.const p) x y).and (plain_onto (Mark.const p) x y)

theorem cover_exists (p : W.has μ) (q : W.has a) (h : Covers W μ a) :
    ∃ g, W.has g ∧ CleanEnumeration μ a g := by
  obtain ⟨g,t,l,m⟩ := h.restrict_graph p q
  refine ⟨_,t,?_,m⟩
  intro z u
  obtain ⟨x,y,d,e,w⟩ := (mem_product _ _ _).mp (l _ u)
  exact ⟨x,d,y,e,w⟩

theorem over_test : LocalRelation W (@Over M D) :=
  fun _ _ _ _ x y => (Plain.ordinal y).and (Plain.before x y)

def Predecessors (t : Obj D) := ∀ x, mem x t → ∀ y, before y x → mem y t
def NoLast (t : Obj D) := ∀ x, mem x t → ∃ y, mem y t ∧ Over x y

theorem transitive_requirement (h : Prepared W (r+1) K) :
    Require W K (r+1) Trans := by
  have u := Scope.lower_level h.first.1
  have p := Require.bounded K h.schemas (cover_test u)
  have q := Require.bounded K h.schemas access_test
  refine (p.and h.toWorking q).weaken ?_
  rintro t v ⟨a,b⟩ x k y l
  have c := Scope.down v.has k
  obtain ⟨g,m,o,w⟩ := a _ k (cover_exists u c (h.cover x c))
  obtain ⟨i,j,d⟩ := w.1 _ l
  have f := v.pair _ _ m (v.small _ j)
  obtain ⟨z,e,r⟩ := b _ f ⟨y,Scope.down c l,access_pair.mpr d⟩
  have s := access_pair.mp r
  exact w.2 _ j _ (o.read s).2 _ l s d ▸ e

theorem predecessor_requirement (h : Prepared W (r+1) K) :
    Require W K (r+1) Predecessors := by
  have q : LocalRelation W PredSet := fun _ _ _ _ x y => pred_plain x y
  refine ((transitive_requirement h).and h.toWorking (Require.bounded K h.schemas q)).weaken ?_
  rintro t v ⟨m,n⟩ x u i l
  obtain ⟨y,p,q⟩ := n x u (pred_exists (Scope.down v.has u))
  exact m _ p _ ((q i).mpr l)

theorem no_last_requirement (h : Prepared W (r+1) K) :
    Require W K (r+1) NoLast := by
  refine (Require.bounded K h.schemas over_test).weaken ?_
  intro t v u x p
  obtain ⟨S,m,l⟩ := Scope.lower_stage (Scope.down v.has p)
  exact u x p ⟨_,Scope.ordinal_of_level m,ordinal_ord S,(before_ordinal _ _).mpr l⟩

#print axioms predecessor_requirement
#print axioms no_last_requirement
end GapStudy.ThreeSort.Local.Obj
