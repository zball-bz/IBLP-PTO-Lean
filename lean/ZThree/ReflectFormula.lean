import ZThree.LargeWitness

/-! Structural reflection of the actual membership syntax.
The bounded quantifier rule uses transitivity; the unbounded
existential rule uses only the successful Skolem requests.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
open OneY.PairPTO.ACA.Second Formula
open OmegaY.PTO.Gap.Thin
variable {M : Model} {D : Basis M} {W : Scope D}
    {K : Space D} {X : Type} {τ : Input D X} {σ : X → ℕ → Obj D}
    {p : Formula} {b : Bool} {j r : ℕ}

def HoldsSet (t : Obj D) (ρ : ℕ → Obj D) : Formula → Prop
  | .eq i j => ρ i=ρ j
  | .rel _ i j => mem (ρ i) (ρ j)
  | .neg p => ¬HoldsSet t ρ p
  | .and p q => HoldsSet t ρ p ∧ HoldsSet t ρ q
  | .ex i p => ∃ x, mem x t ∧ HoldsSet t (update ρ i x) p
  | .mem _ _ | .exSet _ _ => False

theorem set_absolute {t : Obj D} (m : Matrix true p) (u : Trans t)
    {ρ : ℕ → Obj D} (h : ∀ i, mem (ρ i) t) : HoldsSet t ρ p ↔ Val p ρ := by
  induction m generalizing ρ with
  | eq => rfl
  | mem => rfl
  | neg _ ih => exact not_congr (ih h)
  | both _ _ ih jh => exact and_congr (ih h) (jh h)
  | exists' _ e => cases e
  | @bd q i j ne _ ih =>
    have v (x) (l : mem x (ρ j)) :
        HoldsSet t (update ρ i x) q ↔ Val q (update ρ i x) := by
      refine ih ?_
      intro k
      by_cases e : k=i
      · rw [e,update_self];exact u _ (h _) _ l
      rw [update_of_ne e];exact h _
    simp only [bounded,bel,HoldsSet,Val,Formula.Real,update_self,update_of_ne ne.symm]
    exact exists_congr fun x =>
      ⟨fun ⟨_,t,k⟩ => ⟨t,(v x t).mp k⟩,
       fun ⟨b,k⟩ => ⟨u _ (h _) _ b,b,(v x b).mpr k⟩⟩

def Vars (τ : Input D X) (σ : X → ℕ → Obj D) :=
  ∀ i, (fun x => σ x i) ∈ τ

theorem Vars.marks (d : Vars τ σ) (W : Scope D) : Marked W τ σ := fun i => .inl (d i)

theorem Vars.bind (d : Vars τ σ) (i : ℕ) :
    Vars (extra τ) (fun w => update (σ w.1) i w.2) := by
  intro j
  by_cases k : j=i
  · simp only [k,update_self];exact .inl rfl
  simp only [update_of_ne k]
  exact Route.fst τ (d j)

def Agrees (W : Scope D) (τ : Input D X) (σ : X → ℕ → Obj D)
    (p : Formula) (t : Obj D) :=
  Trans t → ∀ x, WithinSet t τ x → (Holds W (σ x) p ↔ HoldsSet t (σ x) p)

variable [OrderedBasis D]

theorem FormulaAt.reflects (s : Prepared W (r+1) K)
    (k : Packs τ) (d : Vars τ σ) (h : FormulaAt b j p) (l : j ≤ r+1) :
    Require W K (r+1) (Agrees W τ σ p) := by
  induction h generalizing X with
  | basic m =>
    refine (Require.trivial _ _ _).weaken ?_
    intro t v _ u x a
    have e (i) := a _ (d i)
    exact (bounded_absolute m (fun i => Scope.down v.has (e i))).trans (set_absolute m u e).symm
  | neg _ ih => exact (ih k d l).weaken fun _ _ q u x m => not_congr (q u x m)
  | both _ _ ih jh =>
    exact ((ih k d l).and s.toWorking (jh k d l)).weaken fun _ _ q u x m =>
      and_congr (q.1 u x m) (q.2 u x m)
  | step _ _ ih => exact ih k d (by omega)
  | @free i q n t ih =>
    let R := fun x y => Holds W (update (σ x) n y) q
    have e := k.existential (P:=R) s ((t.grade s.schemas l ((d.marks W).bind n)).weaken l)
    refine (e.and s.toWorking (ih k.up (d.bind n) l)).weaken ?_
    rintro t v ⟨a,b⟩ u x m
    rw [Holds,HoldsSet]
    constructor
    · intro z
      obtain ⟨y,g,p⟩ := a x m z
      exact ⟨y,g,(b u (x,y) (m.bind g)).mp p⟩
    rintro ⟨y,g,p⟩
    exact ⟨_,Scope.down v.has g,(b u (x,y) (m.bind g)).mpr p⟩
  | limit i j n _ ih =>
    refine (ih k.up (d.bind i) l).weaken ?_
    intro t v a u x m
    simp only [bounded,bel,Holds,HoldsSet,update_self,update_of_ne n.symm]
    refine exists_congr fun y => ?_
    constructor
    · rintro ⟨_,q,h⟩
      have z := u _ (m _ (d j)) _ q
      exact ⟨z,q,(a u (x,y) (m.bind z)).mp h⟩
    rintro ⟨z,q,h⟩
    exact ⟨Scope.down v.has z,q,(a u (x,y) (m.bind z)).mpr h⟩

#print axioms FormulaAt.reflects
end GapStudy.ThreeSort.Local.Obj
