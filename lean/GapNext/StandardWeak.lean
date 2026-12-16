import GapNext.UniqueSolution

/-! Soundness of the weak system on the full standard structure. This checks
arbitrary numerical indices before restricting to externally verified well-orders. -/
namespace GapStudy.GapNext.Weak
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

open GapStudy.ThreeSort.Arithmetic
abbrev Stage (I : ordinary.R) := {i : ordinary.N // ordinary.lower i I}
def stageOrder (B : Local.Ground ordinary) (I E : ordinary.R) (i j : Stage I) :=
  Before B E i.val j.val

theorem standard_wf {B : Local.Ground ordinary} {I E : ordinary.R} (h : Clock B I E) :
    WellFounded (stageOrder B I E) := by
  let R := stageOrder B I E
  refine ⟨fun i => ?_⟩
  by_contra t
  let Z : ordinary.R := fun j => ∃ m : ordinary.lower j I, ¬ Acc R ⟨j,m⟩
  obtain ⟨j,m,e,l⟩ := h.2.2.2 Z ⟨i.val,i.property,i.property,t⟩
  obtain ⟨q,r⟩ := e
  exact r (.intro _ fun k u => by_contradiction fun d => l _ k.property u ⟨k.property,d⟩)

theorem standard_weak (B : Local.Ground ordinary) : Scheme B := by
  intro I E c p σ
  let R := stageOrder B I E
  let wf := standard_wf c
  let previous (i : Stage I) (f : ∀ j, R j i → ordinary.R → Prop) : ordinary.F :=
    fun z => ∃ j h x, address B j.val x=z ∧ f j h x
  let step (i : Stage I) (f : ∀ j, R j i → ordinary.R → Prop) : ordinary.R → Prop :=
    fun x => p.eval (input σ i.val x (previous i f))
  let f : Stage I → ordinary.R → Prop := wf.fix step
  let F : ordinary.F := fun z => ∃ i : Stage I, ∃ x, address B i.val x=z ∧ f i x
  refine ⟨F,?_⟩
  intro i a
  let u : Stage I := ⟨i,a⟩
  let v := previous u (fun j _ => f j)
  refine ⟨v,?_,?_⟩
  · intro z
    constructor
    · rintro ⟨j,h,x,e,l⟩
      exact ⟨⟨j,x,e,l⟩,_,j.property,h,x,e⟩
    rintro ⟨⟨j,x,e,l⟩,k,m,t,y,q⟩
    obtain ⟨rfl,rfl⟩ := inject B (q.trans e.symm)
    exact ⟨j,t,y,e,l⟩
  intro x
  have r : f u x ↔ p.eval (input σ i x v) := by
    exact Iff.of_eq (congrFun (wf.fix_eq step u) x)
  constructor
  · rintro ⟨j,y,e,l⟩
    obtain ⟨q,rfl⟩ := inject B e
    have h : j=u := Subtype.ext q
    subst j
    exact r.mp l
  intro t
  exact ⟨u,x,rfl,r.mpr t⟩

theorem standard_ground : Nonempty (Local.Ground ordinary) :=
  Local.ground (d:=0) all_arithmetic (zero_iff.mpr fun k p σ => all_ca k (.low p) σ)

theorem sound_order (d : Option ℕ) (r : ℕ)
    (p : Derives (calculus base woAll) W (liftFormula (Descent.declaredWO d r))) :
    IsWellOrder {n // Descent.inside standard d n} (fun x y => standard r x.val y.val) := by
  obtain ⟨B⟩ := standard_ground
  have v := (low_iff ordinary _).mp ((semantics _).mp p _ B (standard_weak B))
  obtain ⟨lin,ind⟩ := (Descent.declared_real all_arithmetic _ _).mp
    (v (fun _ => 0) (fun _ _ => False) (fun _ => all_reals _))
  refine {trichotomous := lin.trichotomous,wf := ⟨?_⟩}
  let R := fun x y : {n // Descent.inside standard d n} => standard r x.val y.val
  let P := fun n => ∀ u : Descent.inside standard d n, Acc R ⟨n,u⟩
  have a : ∀ n, Descent.inside standard d n → P n := by
    apply ind P (all_reals P)
    intro n _ prior i
    exact Acc.intro _ fun y e => prior y.val y.property e y.property
  exact fun x => a x.val x.property x.property

#print axioms standard_weak
#print axioms sound_order
end GapStudy.GapNext.Weak

