import KPLevels.OmegaLower
import KPLevels.RealUpper

/-! First-order internal selection over the represented phase
coordinates. Unlike the bounded case, this version can take
the least counterexample to existence of a rank certificate. -/
namespace GapStudy.Phases
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function Reduct Thin Thin.HeadClock BoundedDef
open HeadClock.NameCode (pack pair pair_inj pair_graph)
open OldInduction (old)
noncomputable section
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
attribute [local instance] indexOrder
open GapStudy.Separation

theorem some_known [Nonempty U] {e : Y → U} {b : U} {P : X × Y → Prop}
    (p : FO V (up Γ e) P) (bound : ∀x, Mem V x b ↔ ∃y, e y=x) :
    FO V Γ (fun x => ∃y, P (x,y)) := by
  classical
  obtain ⟨q,m,t,j,l⟩ := p.encoded
  choose g h using fun i => (j i).split (Classical.arbitrary U)
  let σ := fun i (z : X × U) => if t i = (fun z => e z.2) then z.2 else g i z.1
  have v (i) : Term (up Γ id) (σ i) := by
    by_cases k : t i = fun z => e z.2
    · simp only [σ,if_pos k];exact .snd _ _
    simp only [σ,if_neg k]
    exact ((h i).elim And.left And.left).fst _
  have u : FO V Γ (fun x => ∃a, Mem V a b ∧ EdgeCode.Sat V q (fun i => σ i (x,a))) :=
    foSome ((FO.small (Def.mem (.snd _ _) (.const _))).both (apply_fo m v))
  have r (x y) : EdgeCode.Sat V q (fun i => σ i (x,e y)) ↔ P (x,y) := by
    have k : (fun i => σ i (x,e y))=fun i => t i (x,y) := by
      funext i
      unfold σ
      split
      · next p => exact (congrFun p (x,y)).symm
      next p =>
        exact (congrFun ((h i).resolve_right fun u => p u.2).2 (x,y)).symm
    rw [k]
    exact l _
  refine u.congr ?_
  intro x
  constructor
  · rintro ⟨a,k,h⟩
    obtain ⟨y,rfl⟩ := (bound _).mp k
    exact ⟨y,(r x y).mp h⟩
  exact fun ⟨y,t⟩ => ⟨_,(bound _).mpr ⟨_,rfl⟩,(r _ _).mpr t⟩

theorem choose_minimal [Nonempty U] (M : KP V) {e : Y → U} {b : U} {P : Y → Prop}
    (bound : ∀u, Mem V u b ↔ ∃i, e i=u)
    (defn : FO V {e} P) (non : ∃y, P y) :
    ∃y, P y ∧ ∀x, Mem V (e x) (e y) → ¬P x := by
  let Q := fun z => ∃y, e y=z ∧ P y
  have t : Map (up {id} e) {e} Prod.snd := by
    rintro _ rfl
    exact .snd _ _
  have s : FO V {id} Q := some_known (P:=fun z : U × Y => e z.2=z.1 ∧ P z.2)
    ((FO.small (Def.eq (.snd _ _) (ident.fst e))).both (defn.comp t)) bound
  obtain ⟨x,p⟩ := non
  obtain ⟨_,⟨y,rfl,q⟩,l⟩ := M.minimal s ⟨_,x,rfl,p⟩
  exact ⟨y,q,fun z m h => l _ m ⟨z,rfl,h⟩⟩

#print axioms choose_minimal
end
end GapStudy.Phases
