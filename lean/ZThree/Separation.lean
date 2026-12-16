import ZThree.Vectors

/-!
Every standard bounded formula in the upstream language has
separation in the interpreted universe. Variable bounds are handled
by a common bound on the members of the values of a column, followed
by a restriction and projection.
-/
namespace GapStudy.ThreeSort.Local.Obj
open OneY.PairPTO.ACA.Second Formula
open Function OmegaY.PTO.Gap.Thin
variable {M : Model} {D : Basis M} [Adequate D] {a b x y : Obj D}
  {f : Obj D → Obj D} {p : Formula} {P : Obj D → Prop}
  {X : Type} {Γ : Set (X → Obj D)} {R : X → Prop}

theorem Filtered.bounded {S : Obj D → Obj D → Prop}
    (h : Column a f)
    (d : ∀ b, Filtered (product a b) (fun z => S (read true z) (read false z))) :
    Filtered a (fun x => ∃ y, mem y (f x) ∧ S x y) := by
  obtain ⟨b,t⟩ := h.range
  have m := Column.test (Atom.mem _) (Column.project false a b) (h.up b)
  refine (Filtered.project (S:=fun x y => mem y (f x) ∧ S x y) (m.and (d b))).congr ?_
  intro i u
  exact exists_congr fun y => and_iff_right_of_imp fun g => t i u y g.1

theorem matrix (m : Matrix true p) {σ : Obj D → ℕ → Obj D}
    (h : ∀ i, Column a (fun x => σ x i)) (ζ : ℕ → Obj D → Prop) :
    Filtered a (fun x => p.Real (relation D) (fun _ => True) (σ x) ζ) := by
  induction m generalizing a σ with
  | eq i j => exact Column.test (Atom.eq _) (h i) (h j)
  | mem i j => exact Column.test (Atom.mem _) (h i) (h j)
  | neg _ ih => exact (ih h).neg
  | both _ _ ih jh => exact (ih h).and (jh h)
  | exists' _ e => cases e
  | @bd q i j ne _ ih =>
    simp only [bounded,bel,Formula.Real,update_self,update_of_ne ne.symm]
    refine Filtered.bounded (f:=fun x => σ x j)
      (S:=fun x y => q.Real (relation D) (fun _ => True) (update (σ x) i y) ζ)
      (h j) ?_
    intro b
    refine ih (σ:=fun z => update (σ (read true z)) i (read false z)) ?_
    intro k
    by_cases u : k=i
    · simp only [u,update_self]
      exact Column.project false a b
    simp only [update_of_ne u]
    exact (h k).up b

theorem matrix_sep (m : Matrix true p) (u : Obj D) (σ : ℕ → Obj D)
    (ζ : ℕ → Obj D → Prop) :
    ∃ w, ∀ x, mem x w ↔ mem x u ∧ p.Real (relation D) (fun _ => True) (update σ 0 x) ζ := by
  apply matrix (σ:=fun x => update σ 0 x) m _ ζ
  rintro (_|i)
  · simp only [update_self]
    exact Column.id u
  simp only [update_of_ne (Nat.succ_ne_zero _)]
  exact Column.const _ _

theorem read_bounded (r : BoundedDef.Def (relation D) Γ R)
    (σ : Obj D → X) (h : ∀ g ∈ Γ, Column a (g ∘ σ)) : Filtered a (R ∘ σ) := by
  obtain ⟨q,m,e,k,t⟩ := r
  have ok (i) : Column a (fun x => e i (σ x)) := by
    rcases k i with l|⟨c,l⟩
    · exact h _ l
    rw [show (fun x => e i (σ x)) = fun _ => c from funext fun _ => l _]
    exact Column.const _ _
  exact (matrix m (σ:=fun x i => e i (σ x)) ok (fun _ _ => False)).congr fun x _ => t _

theorem separate (h : BoundedDef.Def (relation D) {id} P) (a : Obj D) :
    ∃ t, ∀ z, mem z t ↔ mem z a ∧ P z :=
  read_bounded h id (by rintro _ rfl;exact Column.id a)

theorem empty (D : Basis M) [Adequate D] : ∃ u : Obj D, ∀ z, ¬ mem z u := by
  obtain ⟨x⟩ := occupied D
  exact ⟨minus x x,fun z h => ((mem_minus _ _ _).mp h).2 ((mem_minus _ _ _).mp h).1⟩

#print axioms matrix_sep
#print axioms separate
#print axioms empty
end GapStudy.ThreeSort.Local.Obj
