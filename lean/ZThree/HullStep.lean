import ZThree.HullRules

/-! One simultaneous application of a family of closure rules. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a b c μ t : Obj D} {R : Obj D → Obj D → Obj D → Prop} {r : ℕ}

def Expand (a : Obj D) (R : Obj D → Obj D → Obj D → Prop) (_i x y : Obj D) :=
  ∀ z, mem z y ↔ mem z x ∨ Outputs a R x z

theorem expand_plain (v : W.has a) (d : LocalTriple W R)
    {X : Type} {τ : Input D X} {i x y : X → Obj D}
    (p : Mark W τ x) (q : Mark W τ y) :
    Plain W τ (fun w => Expand a R (i w) (x w) (y w)) := by
  have t : Plain W τ (fun w => ∀ z, mem z (y w) → mem z (x w) ∨ Outputs a R (x w) z) := by
    refine Plain.forallPart false q ?_
    intro Y υ π m z k
    exact (Plain.mem k (m.pull p)).or (output_test v d (m.pull p) k)
  have u : Plain W τ (fun w => Sub (x w) (y w)) := sub_plain p q
  have l : Plain W τ (fun w => ∀ z, mem z a → Outputs a R (x w) z → mem z (y w)) := by
    refine Plain.forallPart false (Mark.const v) ?_
    intro Y υ π m z k
    exact (output_test v d (m.pull p) k).imp (Plain.mem k (m.pull q))
  refine (t.and (u.and l)).congr fun w => ?_
  exact ⟨fun ⟨t,u,l⟩ z => ⟨t z,fun g => g.elim (u _) (fun r => l _ r.1 r)⟩,
    fun k => ⟨fun _ => (k _).mp,fun _ m => (k _).mpr (.inl m),
      fun _ _ t => (k _).mpr (.inr t)⟩⟩

theorem expand_operation (v : W.has a) (d : LocalTriple W R) : Operation W (Expand a R) := by
  refine ⟨fun _ _ i _ _ _ h k => (expand_plain (i:=i) v d h k).grade _ _,?_,?_⟩
  · intro i x _ h
    have p : Predicate W (Outputs a R x) := fun q =>
      (output_test v d (Mark.const h) q).fast
    obtain ⟨b,l,t⟩ := p.sep v
    exact ⟨_,Scope.union (Scope.dbl h l),fun z => subset_union.trans
      (or_congr Iff.rfl ((t _).trans (and_iff_right_of_imp And.left)))⟩
  exact fun _ _ _ _ _ _ _ _ g h => extensional fun z => (g _).trans (h z).symm

omit [Adequate D] in
theorem expand_up {i : Obj D} (p : Expand a R i b c) : Sub b c :=
  fun _ h => (p _).mpr (.inl h)

omit [Adequate D] in
theorem expand_sub {i : Obj D} (p : Expand a R i b c) (h : Sub b a) : Sub c a :=
  fun _ m => ((p _).mp m).elim (h _) And.left

theorem Rule.advance (d : Rule W a μ R) (s : Schemas W (r+1))
    (m : Pairable W μ) (n : TwoIndices μ) (v : W.has b)
    (p : Sub b a) (q : Covers W μ b) {i} (t : Expand a R i b c) :
    Covers W μ c := by
  obtain ⟨u,l,k,w⟩ := d.size _ v p q
  refine (covers_union_two n m s v l q k).sub ?_
  intro z h
  exact subset_union.mpr (((t _).mp h).imp_right (w _))

#print axioms expand_operation
#print axioms Rule.advance
end GapStudy.ThreeSort.Local.Obj
