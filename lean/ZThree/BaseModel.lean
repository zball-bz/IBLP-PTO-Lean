import ZThree.LowArithmetic

/-!
# The zero family level on the full second-order Henkin reduct

The reverse interpretation keeps the very same numbers and sets of
numbers. Families are all predicates on the admitted sets definable
with number and real parameters. No external well-foundedness or
saturation of either sort is assumed.
-/
namespace GapStudy.ThreeSort.Inner
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.SetTree
open GapStudy.ThreeSort.Arithmetic
open Formula Function
variable {N X Y : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
  {Γ : Ctx D X} {Δ : Ctx D Y} {A : SetTree.Arithmetic W D}

def Family (A : SetTree.Arithmetic W D) :=
  {P : R D → Prop // ∀ {X : Type} {Γ : Ctx D X} {f : X → R D},
    Term Γ.real f → Def A Γ (P ∘ f)}

theorem real_nonempty (A : SetTree.Arithmetic W D) : Nonempty (R D) := by
  obtain ⟨x,h⟩ := A.model.existsSet
  exact ⟨⟨x,h⟩⟩

abbrev expand (A : SetTree.Arithmetic W D) : Model where
  N := N
  R := R D
  F := Family A
  num := ⟨A.raw.zero⟩
  real := real_nonempty A
  fam := ⟨⟨fun _ => True,fun {_} {_} {_} _ => Def.top _ _⟩⟩
  pred := W
  lower n X := X.val n
  upper X F := F.val X
  real_ext := fun h => Subtype.ext (funext fun x => propext (h x))
  fam_ext := fun h => Subtype.ext (funext fun x => propext (h x))

theorem same_reals (A : SetTree.Arithmetic W D) : Reals (expand A) = D := by
  funext P
  apply propext
  exact ⟨fun ⟨X,e⟩ => e ▸ X.property,fun h => ⟨⟨P,h⟩,rfl⟩⟩

theorem expanded_base (A : SetTree.Arithmetic W D) : Numeric (expand A) := by
  unfold Numeric
  rw [same_reals]
  exact A.model

theorem define_low {ρ : X → Env (expand A)} {c : ℕ → Family A}
    (n : ∀ j, Term Γ.num (fun x => (ρ x).n j))
    (r : ∀ j, Term Γ.real (fun x => (ρ x).r j))
    (f : ∀ x, (ρ x).f = c) (p : Low) :
    Def A Γ (fun x => p.eval (ρ x)) := by
  induction p generalizing X with
  | eq i j => exact Def.eq _ (n i) (n j)
  | rel a i j => exact Def.rel _ _ (n i) (n j)
  | mem i j => exact Def.mem _ (n i) (r j)
  | elem i j =>
    refine ((c j).property (r i)).congr ?_
    intro x
    simp only [Low.eval,f]
    rfl
  | neg _ ih => exact (ih n r f).neg
  | and _ _ ih jh => exact (ih n r f).and (jh n r f)
  | all k _ ih =>
    cases k with
    | num =>
      apply allN
      intro Y Δ π v t l
      apply ih (ρ:=fun y => (ρ (π y)).bind .num (t y)) _ _
        (fun _ => f _)
      · rintro (_|i)
        · exact l
        exact v.num (n i)
      exact fun i => v.real (r i)
    | real =>
      apply allR
      intro Y Δ π v t l
      apply ih (ρ:=fun y => (ρ (π y)).bind .real (t y)) _ _
        (fun _ => f _)
      · exact fun i => v.num (n i)
      rintro (_|i)
      · exact l
      exact v.real (r i)

theorem expanded_comprehension (A : SetTree.Arithmetic W D) : LowCA (expand A) := by
  intro k p ρ
  cases k with
  | num =>
    let v := fun i => ρ.bind .num i
    have u : Def A (single D) (fun i => p.eval (v i)) := by
      apply define_low (ρ:=v) (c:=ρ.f) _ _ (fun _ => rfl)
      · rintro (_|i)
        · exact arg D
        exact Term.const (ρ.n i)
      exact fun i => Term.const (ρ.r i)
    exact ⟨⟨_,u.close⟩,fun _ => Iff.rfl⟩
  | real =>
    let P := fun x : R D => p.eval (ρ.bind .real x)
    have e : ∀ {X : Type} {Γ : Ctx D X} {f : X → R D},
        Term Γ.real f → Def A Γ (P ∘ f) := by
      intro X Γ f h
      apply define_low (ρ:=fun x => ρ.bind .real (f x)) (c:=ρ.f) _ _ (fun _ => rfl)
      · exact fun i => Term.const (ρ.n i)
      rintro (_|i)
      · exact h
      exact Term.const (ρ.r i)
    exact ⟨⟨P,e⟩,fun _ => Iff.rfl⟩

theorem expanded_zero (A : SetTree.Arithmetic W D) : LevelCA (expand A) 0 :=
  zero_iff.mpr (expanded_comprehension A)

#print axioms define_low
#print axioms expanded_comprehension
#print axioms expanded_base
#print axioms expanded_zero
end GapStudy.ThreeSort.Inner
