import ZThree.ClosedNames

/-! The extension of a fixed clause at a variable ordinal cut is a
bounded relation on four objects. This makes it possible to ask for
witnesses to definitions in the closure itself. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {X : Type} {τ : Input D X} {i x y z : X → Obj D}
    {σ : X → ℕ → Obj D} {a b c v : Obj D} {p : Clause}

def Extension (i : Obj D) (p : Clause) (a b x : Obj D) :=
  ∀ z, mem z x ↔ before z i ∧ Eval (fun t => before t i) (values z a b) p

omit [Adequate D] in
theorem Extension.unique {w : Obj D} (h : Extension v p a b c)
    (k : Extension v p a b w) : c=w :=
  extensional fun _ => (h _).trans (k _).symm

theorem eval_lower (p : Clause) (q : Mark W τ i) (h : Marked W τ σ) :
    Plain W τ (fun w => Eval (fun t => before t (i w)) (σ w) p) := by
  induction p generalizing X with
  | eq k j => exact Plain.eq (h k) (h j)
  | mem k j => exact Plain.mem (h k) (h j)
  | earlier k j => exact Plain.before (h k) (h j)
  | neg _ ih => exact (ih q h).neg
  | and _ _ ih jh => exact (ih q h).and (jh q h)
  | ex j p ih =>
    exact Plain.some (R:=fun x y => Eval (fun t => before t (i x))
      (update (σ x) j y) p) true q (ih q.fst (h.bind j))

theorem eval_values (p : Clause) (k : Mark W τ i) (a : Mark W τ x)
    (b : Mark W τ y) (c : Mark W τ z) :
    Plain W τ (fun w => Eval (fun t => before t (i w)) (values (z w) (x w) (y w)) p) := by
  refine eval_lower p k (σ:=fun w => values (z w) (x w) (y w)) ?_
  intro n
  dsimp only [values]
  split_ifs <;> assumption

theorem extension_plain (p : Clause) (k : Mark W τ i) (a : Mark W τ x)
    (b : Mark W τ y) (c : Mark W τ z) :
    Plain W τ (fun w => Extension (i w) p (x w) (y w) (z w)) := by
  let Q := fun w u => Eval (fun t => before t (i w)) (values u (x w) (y w)) p
  have l : Plain W τ (fun w => ∀ u, mem u (z w) → before u (i w) ∧ Q w u) := by
    refine Plain.forallPart false c ?_
    intro Y υ π m u t
    exact (Plain.before t (m.pull k)).and (eval_values p (m.pull k) (m.pull a) (m.pull b) t)
  have r : Plain W τ (fun w => ∀ u, before u (i w) → Q w u → mem u (z w)) := by
    refine Plain.forallPart true k ?_
    intro Y υ π m u t
    exact (eval_values p (m.pull k) (m.pull a) (m.pull b) t).imp (Plain.mem t (m.pull c))
  exact (l.and r).congr fun _ => ⟨fun ⟨t,v⟩ z =>
    ⟨t z,fun h => v z h.1 h.2⟩,fun e =>
      ⟨fun _ => (e _).mp,fun z h k => (e z).mpr ⟨h,k⟩⟩⟩

end GapStudy.ThreeSort.Local.Obj

namespace GapStudy.ThreeSort.Local.Obj
open Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {S : Space D}
    {a b x : Obj D} {p : Clause}

theorem extension_iff :
    Extension (ordinal S) p a b x ↔ Result S p a b x := by
  unfold Extension Result
  have t : (fun z => before z (ordinal S)) = Inside S :=
    funext fun _ => propext (before_ordinal _ _)
  rw [t]
  exact forall_congr' fun _ =>
    iff_congr Iff.rfl (and_congr (before_ordinal _ _) (eval_on _ _ _))

#print axioms extension_plain
#print axioms extension_iff
end GapStudy.ThreeSort.Local.Obj
