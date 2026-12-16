import ZThree.Windows

/-! Enumerating a canonical predecessor set within an explicitly
bounded search region. With ordinal parameters this is precisely
the enumeration test for stages in the smaller window.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [Adequate D] {U : Scope D}
    {X : Type} {τ : Input D X} {f g h : X → Obj D}
    {S T : Space D} {μ x y a : Obj D}

def Sweep (μ y g : Obj D) :=
  (∀ z, before z y → ∃ i, mem i μ ∧ mem (pair i z) g) ∧
  ∀ i, mem i μ → ∀ z, before z y → ∀ t, before t y →
    mem (pair i z) g → mem (pair i t) g → z=t

def Finds (μ b y : Obj D) := ∃ g, before g b ∧ Sweep μ y g

theorem Mark.sweep (s : Mark U τ f) (b : Mark U τ g) (t : Mark U τ h) :
    Fast U τ (fun w => Sweep (f w) (g w) (h w)) := by
  refine Fast.and (allEarlier b ?_) (allMember s ?_)
  · intro Y υ π m y v
    refine exMember (m.mark s) ?_
    intro Z κ ρ n x k
    exact ((m.trans n).mark t).entry k (n.mark v)
  intro Y υ π m x k
  refine allEarlier (m.mark b) ?_
  intro Z κ ρ n y l
  refine allEarlier ((m.trans n).mark b) ?_
  intro W ξ σ p z v
  have t' := ((m.trans n).trans p).mark t
  have x' := (n.trans p).mark k
  exact (t'.entry x' (p.mark l)).imp ((t'.entry x' v).imp ((p.mark l).eq v))

theorem Mark.finds (s : Mark U τ f) (b : Mark U τ g) (t : Mark U τ h) :
    Fast U τ (fun w => Finds (f w) (g w) (h w)) := by
  refine exEarlier b ?_
  intro Y υ π m y p
  exact (m.mark s).sweep (m.mark t) p

theorem Sweep.sub (p : Sweep μ y a) (h : before x y) : Sweep μ x a :=
  ⟨fun z m => p.1 z (trans m h),fun _ u _ m _ l =>
    p.2 _ u _ (trans m h) _ (trans l h)⟩

theorem sweep_iff {g : Obj D} (p : ∀ z, mem z a ↔ before z y) :
    Sweep μ y g ↔ Onto μ a g := by simp only [Sweep,Onto,p]

theorem finds_iff {b : Obj D} (p : ∀ z, mem z a ↔ before z y)
    (v : ∀ g, U.has g ↔ before g b) :
    Finds μ b y ↔ Covers U μ a := by
  exact exists_congr fun _ => and_congr (v _).symm (sweep_iff p)

end GapStudy.ThreeSort.Local.Obj

namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {U : Scope D}
    {S T : Space D} {μ x y a : Obj D}

theorem finds_level (s : Limit S) :
    Finds μ (ordinal S) (ordinal T) ↔ Covers (.atLimit S s) μ (level T) :=
  finds_iff (level_order T) fun _ => (before_ordinal _ _).symm

theorem Sweep.level {g : Obj D} (v : Onto μ (Obj.level S) g) (p : Inside S y) :
    Sweep μ y g := ((sweep_iff (level_order S)).mpr v).sub ((before_ordinal _ _).mpr p)

#print axioms finds_level
#print axioms Mark.sweep
end GapStudy.ThreeSort.Local.Obj
