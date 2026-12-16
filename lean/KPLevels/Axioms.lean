import KPLevels.Slots

/-! Pure first-order presentations of Δ₀-collection and the
full set induction scheme in the pinned calculus. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Formula EdgeCode

namespace Schema
variable {p : Formula} {σ : ℕ → U} {ζ : ℕ → U → Prop}

def collect (p : Formula) : Formula := .imp
  (.all 0 (.imp (bel 0 2) (.ex 1 p)))
  (.ex 3 (.all 0 (.imp (bel 0 2) (bounded 1 3 p))))

def foundation (p : Formula) : Formula := .imp
  (.all 1 (.imp (.all 0 (.imp (bel 0 1) p)) (.ex 0 (.and (.eq 0 1) p))))
  (.all 0 p)

def Inducts (V : Relation U) (P : U → Prop) :=
  (∀x, (∀y, Mem V y x → P y) → P x) → ∀x, P x

theorem collect_real (m : Matrix true p) (f : ¬p.free false 3) :
    (collect p).Real V (fun _ => True) σ ζ ↔
      Collected V (σ 2) (fun z : U × U => Sat V p (update (update σ 0 z.1) 1 z.2)) := by
  have h (r : ℕ → U) :
      p.Real V (fun _ => True) r ζ ↔ Sat V p r := pure_same rfl m r ζ _ _ _
  simp (disch:=decide) only [collect,Collected,real_all,real_imp,Real,bel,bounded,Mem,
    update_self,update_of_ne,update_comm (show (3:ℕ)≠0 by decide),
    update_comm (show (3:ℕ)≠1 by decide),real_update f,h]

theorem foundation_real (m : Matrix false p) (f : ¬p.free false 1) :
    (foundation p).Real V (fun _ => True) σ ζ ↔ Inducts V (fun x => Sat V p (update σ 0 x)) := by
  have h (r : ℕ → U) :
      p.Real V (fun _ => True) r ζ ↔ Sat V p r := pure_same rfl m r ζ _ _ _
  simp (disch:=decide) only [foundation,Inducts,real_all,real_imp,Real,bel,Mem,
    update_self,update_of_ne,update_comm (show (1:ℕ)≠0 by decide),real_update f,h,exists_eq_left]

inductive Base : Formula → Prop where
  | basic {q : Formula} : Basic true q → Base q
  | collect {q : Formula} : Matrix true q → ¬q.free false 3 → Base (Schema.collect q)
  | induction {q : Formula} : Matrix false q → ¬q.free false 1 → Base (foundation q)

theorem Base.pure (h : Base p) : p.firstOrder := by
  cases h with
  | basic m => exact m.first
  | collect m _ => simp [Schema.collect,firstOrder,Formula.all,Formula.imp,bounded,bel,m.first]
  | induction m _ => simp [foundation,firstOrder,Formula.all,Formula.imp,bel,m.first]

theorem base_iff [Nonempty U] : (∀ p, Base p → Valid V (fun _ => True) p) ↔ KP V := by
  constructor
  · intro h
    refine ⟨fun _ b => h _ (.basic b),?_,?_⟩
    · intro P d a
      obtain ⟨q,m,f,ρ,k,v⟩ := collection_slots d a
      have t := (collect_real m f).mp (h _ (.collect m f) ρ (fun _ _ => False) (fun _ => trivial))
      rw [k] at t
      have e : (fun z : U × U => Sat V q (update (update ρ 0 z.1) 1 z.2))=P :=
        funext fun _ => propext (v _ _)
      rwa [e] at t
    intro P d
    obtain ⟨q,m,f,ρ,v⟩ := induction_slots d
    have t := (foundation_real m f).mp
      (h _ (.induction m f) ρ (fun _ _ => False) (fun _ => trivial))
    have e : (fun x => Sat V q (update ρ 0 x))=P := funext fun x => propext (v x)
    rw [e] at t
    exact t
  intro M p h
  cases h with
  | basic m => exact M.basic _ m
  | @collect q m f =>
    intro ρ η _
    apply (collect_real m f).mpr
    apply M.collection
    apply Def.apply m (e:=fun i (z : U × U) => update (update ρ 0 z.1) 1 z.2 i)
    intro i
    by_cases l : i=1
    · subst i;simp only [update_self];exact .snd _ _
    simp only [update_of_ne l]
    by_cases e : i=0
    · subst i;simp only [update_self];exact ident.fst _
    simp only [update_of_ne e];exact .const _
  | @induction q m f =>
    intro ρ η _
    apply (foundation_real m f).mpr
    refine M.induction (P:=fun x => Sat V q (update ρ 0 x)) ?_
    apply apply_fo m (σ:=fun i x => update ρ 0 x i)
    intro i
    by_cases e : i=0
    · subst i;simp only [update_self];exact ident
    simp only [update_of_ne e];exact .const _

#print axioms base_iff
end Schema
end
end GapStudy.Separation
