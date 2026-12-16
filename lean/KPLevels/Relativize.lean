import KPLevels.Room

/-! A fixed first-order formula evaluated over the head becomes
a bounded predicate in the ambient model by the very same slot
translation as for histories. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse Formula

theorem pure_same {T : Relation U} {q : Formula} {s : Bool}
    (e : Mem V = Mem T) (m : Matrix s q) (σ : ℕ → U)
    (ζ θ : ℕ → U → Prop) (D E : (U → Prop) → Prop) :
    q.Real V D σ ζ ↔ q.Real T E σ θ := by
  induction m generalizing σ with
  | eq => rfl
  | mem =>
    change Mem V _ _ ↔ Mem T _ _
    rw [e]
  | neg _ ih => exact not_congr (ih _)
  | both _ _ ih jh => exact and_congr (ih _) (jh _)
  | exists' _ _ _ ih => exact exists_congr fun _ => ih _
  | bd _ _ _ _ ih =>
    refine exists_congr fun _ => and_congr ?_ (ih _)
    change Mem V _ _ ↔ Mem T _ _
    rw [e]

theorem in_frame_real {q : Formula} (m : Matrix false q)
    (σ : ℕ → Inside V c) (ζ : ℕ → Inside V c → Prop) :
    InFrame V c q (fun i => (σ i).val) ↔ q.Real (inner V c) (fun _ => True) σ ζ :=
  (in_frame q m σ).trans (pure_same rfl m σ _ ζ _ _)

theorem test_one (q : Formula) (σ : ℕ → Inside V c) :
    Def V {id} (fun x => InFrame V c q (update (fun i => (σ i).val) 0 x)) := by
  apply check_frame (σ:=fun i x => update (fun j => (σ j).val) 0 x i)
  intro i
  by_cases e : i=0
  · subst i;simp only [update_self];exact ident
  simp only [update_of_ne e];exact .const _

theorem test_two (q : Formula) (σ : ℕ → Inside V c) :
    Def V (up {id} id) (fun x : U × U =>
      InFrame V c q (update (update (fun i => (σ i).val) 0 x.1) 1 x.2)) := by
  apply check_frame (σ:=fun i (x : U × U) => update (update (fun j => (σ j).val) 0 x.1) 1 x.2 i)
  intro i
  by_cases l : i=1
  · subst i;simp only [update_self];exact .snd _ _
  simp only [update_of_ne l]
  by_cases e : i=0
  · subst i;simp only [update_self];exact ident.fst id
  simp only [update_of_ne e];exact .const _

namespace HeadRoom
variable (A : HeadRoom V w z) [Nonempty U]
include A

theorem separate {q : Formula} (m : Matrix false q)
    (σ : ℕ → Inside V z) (ζ : ℕ → Inside V z → Prop) :
    ∃ y, ∀x, Mem (inner V z) x y ↔ Mem (inner V z) x (σ 1) ∧
      q.Real (inner V z) (fun _ => True) (update σ 0 x) ζ := by
  obtain ⟨y,v⟩ := A.kp.separate (σ 1).val (test_one q σ)
  have hy := A.subset (σ 1).property (y:=y) (fun _ h => ((v _).mp h).1)
  refine ⟨⟨y,hy⟩,fun x => (v _).trans (and_congr Iff.rfl ?_)⟩
  have h := in_frame_real m (update σ 0 x) ζ
  rwa [val_update] at h

theorem replace {q : Formula} (m : Matrix false q)
    (σ : ℕ → Inside V z) (ζ : ℕ → Inside V z → Prop)
    (d : ∀x, Mem (inner V z) x (σ 2) → ∃ y, ∀t,
      q.Real (inner V z) (fun _ => True) (update (update σ 0 x) 1 t) ζ ↔ t=y) :
    ∃ b, ∀ y, Mem (inner V z) y b ↔ ∃x, Mem (inner V z) x (σ 2) ∧
      q.Real (inner V z) (fun _ => True) (update (update σ 0 x) 1 y) ζ := by
  let R := fun x y => Mem V y z ∧
    InFrame V z q (update (update (fun i => (σ i).val) 0 x) 1 y)
  have t : Def V (up {id} id) (fun x : U × U => R x.1 x.2) :=
    (Def.mem (.snd _ _) (.const z)).and (test_two q σ)
  have norm (x y : Inside V z) :
      R x.val y.val ↔ q.Real (inner V z) (fun _ => True) (update (update σ 0 x) 1 y) ζ := by
    have l := in_frame_real m (update (update σ 0 x) 1 y) ζ
    rw [val_update,val_update] at l
    exact (and_iff_right y.property).trans l
  have dim (x) (k : Mem V x (σ 2).val) : ∃y, ∀t, R x t ↔ t=y := by
    let a : Inside V z := ⟨x,A.tr _ (σ 2).property _ k⟩
    obtain ⟨y,e⟩ := d a k
    refine ⟨y.val,fun t => ?_⟩
    constructor
    · intro h
      exact congrArg Subtype.val ((e ⟨t,h.1⟩).mp ((norm a _).mp h))
    rintro rfl
    exact (norm a y).mpr ((e _).mpr rfl)
  have total : TotalOn V (σ 2).val R :=
    fun x k => let ⟨y,e⟩ := dim x k; ⟨y,(e _).mpr rfl⟩
  have single : SingleOn V (σ 2).val R := by
    intro x k y y' l r
    obtain ⟨t,e⟩ := dim x k
    exact ((e _).mp l).trans ((e _).mp r).symm
  obtain ⟨b,v⟩ := A.kp.image (E1.bounded t) total single
  have sub : Sub V b z := by
    intro x h
    obtain ⟨_,_,m⟩ := (v _).mp h
    exact m.1
  have old := A.by_cover (σ 2).property sub t (fun y => (v y).mp) single
  refine ⟨⟨b,old⟩,fun y => (v _).trans ?_⟩
  constructor
  · rintro ⟨x,k,v⟩
    let u : Inside V z := ⟨x,A.tr _ (σ 2).property _ k⟩
    exact ⟨u,k,(norm u _).mp v⟩
  rintro ⟨x,k,v⟩
  exact ⟨_,k,(norm x y).mpr v⟩

#print axioms replace
end HeadRoom
end
end GapStudy.Separation
