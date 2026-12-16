import ZThree.FormulaCost

/-! Separation and partial collection in the actual first-order
membership structure. Variables in the object language can be
rebound at arbitrary positions. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function
open OneY.PairPTO.ACA.Second Formula
variable {M : Model} {D : Basis M} {W : Scope D}
    {X : Type} {p : Formula} {b : Bool} {j r : ℕ}

theorem update_read (ρ : ℕ → Member W) (i : ℕ) (a : Member W) :
    Subtype.val ∘ update ρ i a = update (Subtype.val ∘ ρ) i a.val := by
  funext k
  by_cases h : k=i <;> simp [h]

variable [Adequate D]

theorem FormulaAt.separate (h : FormulaAt b j p) (s : Schemas W r) (l : j ≤ r)
    (ρ : ℕ → Member W) (ζ : ℕ → Member W → Prop) (i : ℕ) (a : Member W) :
    ∃ v : Member W, ∀ x : Member W, mem x.val v.val ↔ mem x.val a.val ∧
      p.Real (partRelation W) (fun _ => True) (update ρ i x) ζ := by
  obtain ⟨c,t,e⟩ := (s.rules j l).sep (h.unary s l ρ i) a.property
  refine ⟨⟨c,t⟩,fun x => (e x.val).trans (and_congr Iff.rfl ?_)⟩
  rw [subtype_read h.matrix,update_read]

omit [Adequate D] in
theorem lift_collection {a : Member W} {R : Obj D → Obj D → Prop}
    {Q : Member W → Member W → Prop}
    (p : Collects W a.val R) (e : ∀ x y, Q x y ↔ R x.val y.val) :
    ∃ c : Member W, ∀ x : Member W, mem x.val a.val →
      (∃ y, Q x y) → ∃ y : Member W, mem y.val c.val ∧ Q x y := by
  obtain ⟨c,t,l⟩ := p
  refine ⟨⟨c,t⟩,?_⟩
  rintro x h ⟨y,u⟩
  obtain ⟨z,m,v⟩ := l _ h ⟨_,y.property,(e x y).mp u⟩
  exact ⟨⟨_,Scope.down t m⟩,m,(e _ _).mpr v⟩

theorem FormulaAt.collect (h : FormulaAt false (j+1) p) (s : Schemas W r) (l : j < r)
    (ρ : ℕ → Member W) (ζ : ℕ → Member W → Prop) (i k : ℕ) (a : Member W) :
    ∃ c : Member W, ∀ x : Member W, mem x.val a.val →
      (∃ y, p.Real (partRelation W) (fun _ => True) (update (update ρ i x) k y) ζ) →
      ∃ y : Member W, mem y.val c.val ∧
        p.Real (partRelation W) (fun _ => True) (update (update ρ i x) k y) ζ := by
  let R := fun x y => Holds W (update (update (Subtype.val ∘ ρ) i x) k y) p
  refine lift_collection (R:=R) (a:=a)
    ((s.sigma j l) (h.binary s l ρ i k) a.property) ?_
  intro x y
  rw [subtype_read h.matrix,update_read,update_read]

#print axioms FormulaAt.separate
#print axioms FormulaAt.collect
end GapStudy.ThreeSort.Local.Obj
