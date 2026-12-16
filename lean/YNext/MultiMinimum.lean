import YNext.MultiVisible

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {u₀ z₀ : Y→B.U} {r₀ t₀ : Y→Index B m}
variable {a₀ b₀ : Moment B m} {s t p : Index B m} {R S : Table B m}
variable {A C : Y→Table B m}


/-! Internal induction in the full address space, even when some
addresses have no demand and no allocated stage. At each coordinate
the minimization is over a bounded predicate on the old axis. -/
variable {P : Moment B m→Prop}

theorem least_value (p : InternalTest P) (t : ∃ z, P z) (f : Moment B m→Ord B)
    (d : ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄ (t : Y→Moment B m), Seen B Γ t → Place B Γ (f ∘ t)) :
    ∃ z, P z ∧ ∀ w, P w → f z≤f w := by
  have s : BoundedDef.Def B.V {Canonical.Axis.val} (fun i : Ord B => ∃ w, P w ∧ f w=i) := by
    refine exposed (exMoment ?_)
    intro Z Δ π h x u
    exact (p x u (Supports.comp enough h)).and (Eval.axis_eq (d x u)
      (Eval.axis (h.term (available (.inl rfl)))))
  obtain ⟨_,⟨z,h,rfl⟩,l⟩ := Bare.Endpoint.least_axis s
    (by obtain ⟨x,h⟩ := t;exact ⟨_,_,h,rfl⟩)
  exact ⟨z,h,fun w g => not_lt.mp (fun t => l _ t ⟨_,g,rfl⟩)⟩

def Matches (z w : Moment B m) (k : ℕ) :=
  ∀ i : Fin (dim B), i.val<k → ofLex z.digit i=ofLex w.digit i

theorem matches_small (z : Moment B m) (k : ℕ) (p : Seen B Γ τ) :
    Def B.H Γ (fun y => Matches z (τ y) k) :=
  Def.finite B.H (fun i => (Def.constProp _ _).imp
    (Eval.axis_eq (Eval.constAxis _) (p.digit i)))

theorem least_prefix (p : InternalTest P) (t : ∃ z, P z) (k : ℕ) (l : k≤dim B) :
    ∃ z, P z ∧ ∀ w, P w → ∀ i : Fin (dim B), i.val<k → Matches z w i.val →
      ofLex z.digit i≤ofLex w.digit i := by
  induction k with
  | zero =>
    obtain ⟨z,h⟩ := t
    exact ⟨z,h,fun _ _ _ a => (Nat.not_lt_zero _ a).elim⟩
  | succ k ih =>
    obtain ⟨z,h,a⟩ := ih (Nat.le_of_succ_le l)
    let i : Fin (dim B) := ⟨k,l⟩
    let Q := fun w => P w ∧ Matches z w k
    have e : InternalTest Q :=
      fun _ _ x u v => (p x u v).and (matches_small z k u)
    obtain ⟨q,⟨b,y⟩,r⟩ := least_value e ⟨z,h,fun _ _ => rfl⟩ (fun w => ofLex w.digit i)
      (fun _ _ _ t => t.digit i)
    refine ⟨q,b,?_⟩
    intro w e j hj m
    rcases (Nat.le_of_lt_succ hj).lt_or_eq with hj|hj
    · exact (y j hj).symm.trans_le (a w e j hj (fun s c => (y _ (c.trans hj)).trans (m s c)))
    obtain rfl : j=i := Fin.ext hj
    exact r w ⟨e,fun s c => (y s c).trans (m s c)⟩

theorem least_digit (p : InternalTest P) (t : ∃ z, P z) :
    ∃ z, P z ∧ ∀ w, P w → z.digit≤w.digit := by
  obtain ⟨z,h,a⟩ := least_prefix p t (dim B) le_rfl
  refine ⟨z,h,fun w e => not_lt.mp ?_⟩
  rintro ⟨i,g,l⟩
  exact l.not_ge (a w e i i.isLt (fun j u => (g _ u).symm))

theorem least_finite {k : ℕ} (t : ∃ z, P z) (f : Moment B m→Fin k) :
    ∃ z, P z ∧ ∀ w, P w → f z≤f w := by
  let Q := {i | ∃ z, P z ∧ f z=i}
  have e : Q.Nonempty := by obtain ⟨z,h⟩ := t;exact ⟨_,_,h,rfl⟩
  obtain ⟨z,h,v⟩ := (show wellFounded_lt.min Q e ∈ Q from wellFounded_lt.min_mem _ _)
  exact ⟨z,h,fun w g => v.trans_le (not_lt.mp (wellFounded_lt.not_lt_min Q
    (show f w∈Q from ⟨w,g,rfl⟩)))⟩

#print axioms least_digit
end
end YNext.Inside.Language.Multi
