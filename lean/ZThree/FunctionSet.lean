import ZThree.Graphs

/-! The set of all internal functions with small domain and with
range in a chosen initial cardinal section. This includes both
omega-sequences of countable ordinals and sequences of arbitrary
objects from that stage.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a b g x y z : Obj D} {X : Type} {τ : Input D X} {i j h : X → Obj D}

def Functions (W : Scope D) (a b u : Obj D) :=
  W.has u ∧ ∀ g, mem g u ↔ W.has g ∧ MapOn a b g

theorem typed_plain (p : Mark W τ i) (q : Mark W τ j) (t : Mark W τ h) :
    Plain W τ (fun w => Typed (i w) (j w) (h w)) := by
  refine Plain.forallPart false t ?_
  intro Y υ π m z d
  refine Plain.existsPart false (m.pull p) ?_
  intro Z κ ρ n x u
  refine Plain.existsPart false ((m.trans n).pull q) ?_
  intro T ξ σ l y v
  exact Plain.pair ((n.trans l).pull d) (l.pull u) v

theorem functional_plain (p : Mark W τ i) (q : Mark W τ j) (t : Mark W τ h) :
    Plain W τ (fun w => Functional (i w) (j w) (h w)) := by
  refine Plain.forallPart false p ?_
  intro Y υ π m x d
  refine Plain.forallPart false (m.pull q) ?_
  intro Z κ ρ n y u
  refine Plain.forallPart false ((m.trans n).pull q) ?_
  intro T ξ σ l z v
  have g := ((m.trans n).trans l).pull t
  have x' := (n.trans l).pull d
  have y' := l.pull u
  exact (Plain.entry g x' y').imp ((Plain.entry g x' v).imp (Plain.eq y' v))

theorem map_plain (p : Mark W τ i) (q : Mark W τ j) (t : Mark W τ h) :
    Plain W τ (fun w => MapOn (i w) (j w) (h w)) := by
  refine (typed_plain p q t).and ((functional_plain p q t).and (Plain.forallPart false p ?_))
  intro Y υ π m x d
  refine Plain.existsPart false (m.pull q) ?_
  intro Z κ ρ n y u
  exact Plain.entry ((m.trans n).pull t) (n.pull d) u

theorem Typed.inside {S : Space D} (l : Limit S) (p : Typed a b g)
    (u : Sub a (level S)) (v : Sub b (level S)) : Sub g (level S) := by
  intro z m
  obtain ⟨x,t,y,k,rfl⟩ := p _ m
  exact (mem_level _ _).mpr (in_pair l ((mem_level _ _).mp (u _ t)) ((mem_level _ _).mp (v _ k)))

end GapStudy.ThreeSort.Local.Obj

namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {a b μ g : Obj D} {S : Space D} {r : ℕ}

theorem Cardinal.function_set (k : Cardinal W μ (ordinal S)) (s : Schemas W (r+1))
    (n : Numerical W) (p : Reservoir W μ) (u : W.has a) (v : W.has b)
    (c : Covers W μ a) (l : Sub a (level S)) (m : Sub b (level S)) :
    ∃ y, Functions W a b y ∧ Sub y (level S) := by
  have w := Scope.lower_level k.1
  have q := map_plain (Mark.const u) (Mark.const v) (Mark.id W)
  obtain ⟨y,t,h⟩ := q.fast.sep w
  refine ⟨y,⟨t,fun z => (h z).trans ?_⟩,fun _ e => ((h _).mp e).1⟩
  constructor
  · exact fun d => ⟨Scope.down w d.1,d.2⟩
  rintro ⟨e,d⟩
  have f := c.trans (d.cover u e) p.coding.1 u e
  exact ⟨(mem_level _ _).mpr (k.closed s p n e (d.1.inside (k.limit s p) l m) f),d⟩

theorem Working.sequence_set (h : Working W (r+1) (ordinal S))
    (u : W.has b) (m : Sub b (level S)) :
    ∃ y, Functions W (omegaObj D) b y ∧ Sub y (level S) := by
  have k := ((mem_ordinal _ _).mp h.omega_lt).1
  exact h.first.function_set h.schemas h.numbers h.numbers.reservoir
    h.numbers.omega u (Covers.refl h.numbers.omega)
    (fun _ l => (mem_level _ _).mpr (k.down l)) m

theorem Working.omega_kappa (h : Working W (r+1) (ordinal S)) :
    ∃ y, Functions W (omegaObj D) (ordinal S) y ∧ Sub y (level S) :=
  h.sequence_set h.first.1 fun _ m => (mem_level _ _).mpr ((mem_ordinal _ _).mp m).1

theorem Working.omega_level (h : Working W (r+1) (ordinal S)) :
    ∃ y, Functions W (omegaObj D) (level S) y ∧ Sub y (level S) :=
  h.sequence_set (Scope.lower_level h.first.1) (.refl _)

#print axioms Working.omega_kappa
#print axioms Working.omega_level
end GapStudy.ThreeSort.Local.Obj
