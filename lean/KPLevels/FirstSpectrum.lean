import KPLevels.KLower

/-! The precise first-level separation scheme, including arbitrary
existing parameters, and conservativity for the same recursive
WO sentences on K. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Formula EdgeCode OneY.PairPTO
namespace Schema
variable {p : Formula} {σ : ℕ → U} {ζ : ℕ → U → Prop}

def firstAx (p : Formula) : Formula :=
  .imp (tag 7 2) (.ex 3 (.all 0 (iffF (bel 0 3) (.and (bel 0 2) (.ex 1 p)))))

def First : Set Formula :=
  {q | ∃p, Matrix true p ∧ ¬p.free false 3 ∧ q=firstAx p}

def FirstQ (V : Relation U) (p : Formula) (σ : ℕ → U) (x : U) :=
  ∃y, Sat V p (update (update σ 0 x) 1 y)

theorem first_real (m : Matrix true p) (f : ¬p.free false 3) :
    (firstAx p).Real V (fun _ => True) σ ζ ↔
      (V 7 (σ 2) (σ 2) → Separated V (σ 2) (FirstQ V p σ)) := by
  have h (r : ℕ → U) : p.Real V (fun _ => True) r ζ ↔ Sat V p r := pure_same rfl m r ζ _ _ _
  simp (disch:=decide) only [firstAx,Separated,FirstQ,tag,real_all,real_imp,real_iffF,
    Real,bel,Mem,update_self,update_of_ne,update_comm (show (3:ℕ)≠0 by decide),
    update_comm (show (3:ℕ)≠1 by decide),real_update f,h]

theorem first_test (m : Matrix true p) (σ : ℕ → U) : E1 V {id} (FirstQ V p σ) := by
  apply E1.some
  apply Def.apply m (e:=fun i (z : U × U) => update (update σ 0 z.1) 1 z.2 i)
  intro i
  by_cases h : i=1
  · subst i;simp only [update_self];exact .snd _ _
  simp only [update_of_ne h]
  by_cases f : i=0
  · subst i;simp only [update_self];exact ident.fst _
  simp only [update_of_ne f];exact .const _

theorem first_pure (e : p ∈ First) : p.firstOrder := by
  obtain ⟨_,m,_,rfl⟩ := e
  simp [firstAx,tag,firstOrder,Formula.all,Formula.imp,iffF,bel,m.first]

theorem first_models (named : Head.Named V 7 w) : Models V First ↔ Sep1 V w := by
  constructor
  · rintro h P ⟨B,d,u⟩
    obtain ⟨p,m,f,ρ,k,v⟩ := collection_slots d w
    have t := (first_real m f).mp (h _ ⟨_,m,f,rfl⟩ ρ (fun _ _ => False) (fun _ => trivial))
      ((named _).mpr k)
    have e : FirstQ V p ρ=P := funext fun x =>
      propext ((exists_congr (v x)).trans (u x).symm)
    rwa [k,e] at t
  rintro h _ ⟨p,m,f,rfl⟩ σ ζ _
  exact (first_real m f).mpr fun a => (named _).mp a ▸ h _ (first_test m σ)

theorem marked_first_scheme [Nonempty U] (h : Models V Marked) : Models V First := by
  obtain ⟨M,l,w,a,z,n,q,_,t⟩ := marked_models.mp h
  have e : Head.Named V 7 w := fun x => (t x x).2.2.2.1
  exact (first_models e).mpr (M.first l n q)

theorem first_wo (Q : Declared.Order) :
    Bare.proves (KNamed ∪ First) Q ↔ Bare.proves KNamed Q := by
  constructor
  · intro h
    apply (same_wo Q).mpr
    apply (Bare.proof_iff (fun _ e => marked_first e) Q).mpr
    intro U _ V m
    refine (Bare.proof_iff (fun p e => e.elim named_first first_pure) Q).mp h V ?_
    intro p t
    exact t.elim (marked_named m _) (marked_first_scheme m _)
  exact fun h => OneY.PairPTO.Calibration.Derives.mono h Set.subset_union_left

theorem first_size : Bare.pto (KNamed ∪ First) = Bare.pto KNamed := by
  exact congrArg sSup (show Bare.types (KNamed ∪ First)=Bare.types KNamed from
    Set.ext fun _ => exists_congr fun Q => and_congr (first_wo Q) Iff.rfl)

#print axioms first_models
#print axioms first_wo
#print axioms first_size
end Schema
end
end GapStudy.Separation
