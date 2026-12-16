import KPLevels.TwoSlots

/-! Actual strict two-quantifier schemes of separation on omega,
including their conditional version with complementary definitions. -/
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
variable {p q : Formula} {σ : ℕ → U} {ζ : ℕ → U → Prop}

def upper (p : Formula) : Formula := .ex 1 (.all 4 p)
def fullAx (p : Formula) : Formula :=
  .imp (tag 7 2) (.ex 3 (.all 0 (iffF (bel 0 3) (.and (bel 0 2) (upper p)))))
def pairedAx (p q : Formula) : Formula :=
  .imp (.all 0 (.imp (bel 0 2) (iffF (upper p) (.neg (upper q))))) (fullAx p)

def FullTwo : Set Formula :=
  {r | ∃p, Matrix true p ∧ ¬p.free false 3 ∧ r=fullAx p}

def PairedTwo : Set Formula :=
  {r | ∃p q, Matrix true p ∧ Matrix true q ∧ ¬p.free false 3 ∧ ¬q.free false 3 ∧ r=pairedAx p q}

theorem full_real (m : Matrix true p) (f : ¬p.free false 3) :
    (fullAx p).Real V (fun _ => True) σ ζ ↔
      (V 7 (σ 2) (σ 2) → Separated V (σ 2) (SecondQ V p σ)) := by
  have h (r : ℕ → U) : p.Real V (fun _ => True) r ζ ↔ Sat V p r := pure_same rfl m r ζ _ _ _
  simp (disch:=decide) only [fullAx,Separated,SecondQ,upper,tag,real_all,real_imp,real_iffF,
    Real,bel,Mem,update_self,update_of_ne,update_comm (show (3:ℕ)≠0 by decide),
    update_comm (show (3:ℕ)≠1 by decide),update_comm (show (3:ℕ)≠4 by decide),real_update f,h]

theorem paired_real (m : Matrix true p) (n : Matrix true q) (f : ¬p.free false 3) :
    (pairedAx p q).Real V (fun _ => True) σ ζ ↔
      ((∀x, Mem V x (σ 2) → (SecondQ V p σ x ↔ ¬SecondQ V q σ x)) →
        V 7 (σ 2) (σ 2) → Separated V (σ 2) (SecondQ V p σ)) := by
  have h (r : ℕ → U) : p.Real V (fun _ => True) r ζ ↔ Sat V p r := pure_same rfl m r ζ _ _ _
  have k (r : ℕ → U) : q.Real V (fun _ => True) r ζ ↔ Sat V q r := pure_same rfl n r ζ _ _ _
  rw [pairedAx,real_imp,full_real m f]
  simp (disch:=decide) only [SecondQ,upper,real_all,real_imp,real_iffF,Real,
    bel,Mem,update_self,update_of_ne,h,k]

theorem full_pure (h : p ∈ FullTwo) : p.firstOrder := by
  obtain ⟨_,m,_,rfl⟩ := h
  simp [fullAx,upper,tag,firstOrder,Formula.all,Formula.imp,iffF,bel,m.first]

theorem paired_pure (h : p ∈ PairedTwo) : p.firstOrder := by
  obtain ⟨_,_,m,n,_,_,rfl⟩ := h
  simp [pairedAx,fullAx,upper,tag,firstOrder,Formula.all,Formula.imp,iffF,bel,m.first,n.first]

variable [Nonempty U]

theorem full_models (named : Head.Named V 7 w) : Models V FullTwo ↔ Sep2 V w := by
  constructor
  · intro h P d
    obtain ⟨p,m,f,v,t⟩ := second_slots d 0
    obtain ⟨σ,u,a,_⟩ := coupled w v v
    have e := (full_real m f).mp (h _ ⟨_,m,f,rfl⟩ σ (fun _ _ => False) (fun _ => trivial))
      ((named _).mpr u)
    rwa [u,t _ a] at e
  rintro h _ ⟨p,m,f,rfl⟩ σ ζ _
  exact (full_real m f).mpr fun a => (named _).mp a ▸ h _ (second_test m σ)

theorem paired_models (named : Head.Named V 7 w) : Models V PairedTwo ↔ Delta2 V w := by
  constructor
  · intro h P Q d e v
    obtain ⟨p,m,f,u,b⟩ := second_slots d 0
    obtain ⟨q,n,j,t,k⟩ := second_slots e 1
    obtain ⟨σ,l,a,c⟩ := coupled w u t
    have r := (paired_real m n f).mp
      (h _ ⟨_,_,m,n,f,j,rfl⟩ σ (fun _ _ => False) (fun _ => trivial))
    rw [l,b _ a,k _ c] at r
    exact r v ((named _).mpr rfl)
  rintro h _ ⟨p,q,m,n,f,_,rfl⟩ σ ζ _
  apply (paired_real m n f).mpr
  intro eq r
  have e := (named _).mp r
  rw [e] at eq ⊢
  exact h _ _ (second_test m σ) (second_test n σ) eq

theorem rank_on_reals (h : Models V (Marked ∪ PairedTwo)) :
    ∃ w a d, Head.Omega V w ∧ FirstUncountable V a w ∧ AllReals V w d ∧ Ranking V d w := by
  obtain ⟨M,l,w,a,z,n,q,_,t⟩ := (marked_models (V:=V)).mp fun _ e => h _ (.inl e)
  have named : Head.Named V 7 w := fun x => (t x x).2.2.2.1
  have s := (paired_models named).mp (fun _ e => h _ (.inr e))
  obtain ⟨d,_,v,_,k⟩ := M.rank_reals l n q s
  exact ⟨w,a,d,n,q,v,k⟩

#print axioms paired_models
#print axioms full_models
#print axioms rank_on_reals
end Schema
end
end GapStudy.Separation
