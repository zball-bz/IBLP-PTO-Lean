import ZThree.ClosureAtCardinal

/-! The internal collection of all reals is a set, as is the
power set relative to the chosen model of any object lying below
its first uncountable stage. No ambient power set is asserted. -/
namespace GapStudy.ThreeSort.Local.Obj
open Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {a b μ κ : Obj D} {r : ℕ} {S T : Space D}

def Power (W : Scope D) (a b : Obj D) :=
  W.has b ∧ ∀ x, mem x b ↔ W.has x ∧ Sub x a

theorem Working.all_subsets (h : Working W (r+1) (ordinal S)) (u : Inside S a) :
    ∃ b, Power W a b ∧ Sub b (level S) := by
  have w := Scope.lower_level h.first.1
  have v := Scope.down w ((mem_level _ _).mpr u)
  obtain ⟨T,t,p⟩ := earlier_stage h.is_limit u
  have q := sub_fast (Mark.id W) (Mark.const v)
  obtain ⟨b,l,k⟩ := q.sep w
  refine ⟨b,⟨l,fun x => (k x).trans ?_⟩,fun _ b => ((k _).mp b).1⟩
  exact ⟨fun e => ⟨Scope.down w e.1,e.2⟩,fun ⟨j,d⟩ =>
    ⟨(mem_level _ _).mpr (h.subset t j fun _ m =>
      (mem_level _ _).mpr (p.down (d _ m))),d⟩⟩

theorem Working.reals (h : Working W (r+1) κ) : ∃ b, Power W (omegaObj D) b := by
  obtain ⟨S,rfl⟩ := all_ordinals h.first.2.1
  have t := ((mem_ordinal _ _).mp h.omega_lt).1
  obtain ⟨b,v,_⟩ := h.all_subsets t
  exact ⟨_,v⟩

theorem Working.small_sequences {f : Obj D → Obj D} (h : Working W (r+1) (ordinal S))
    (k : SetMap W (omegaObj D) f)
    (p : ∀ x, Here x → Inside S (f x)) :
    ∃ b, Inside S b ∧ RangeOf f (omegaObj D) b := by
  obtain ⟨b,v,l⟩ := k.range h.numbers.omega
  have d := k.range_covered l h.numbers.omega h.numbers.omega v (Covers.refl h.numbers.omega)
  refine ⟨b,h.closed v ?_ d,l⟩
  intro z m
  obtain ⟨x,n,rfl⟩ := (l _).mp m
  exact (mem_level _ _).mpr (p _ n)

#print axioms Working.reals
#print axioms Working.closed
end GapStudy.ThreeSort.Local.Obj
