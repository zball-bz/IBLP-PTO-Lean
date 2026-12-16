import KPLevels.FirstSpectrum

/-! Two independent strict Σ₂ formulas must be able to share
one environment without identifying any parameters. The even
and odd slots starting at 6 are reserved for them respectively. -/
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

def SecondQ (V : Relation U) (p : Formula) (σ : ℕ → U) (x : U) :=
  ∃y, ∀z, Sat V p (update (update (update σ 0 x) 1 y) 4 z)

theorem second_test {p : Formula} (m : Matrix true p) (σ : ℕ → U) :
    E2 V {id} (SecondQ V p σ) := by
  apply strict_form.mpr
  let e := fun i (z : (U × U) × U) => update (update (update σ 0 z.1.1) 1 z.1.2) 4 z.2 i
  refine ⟨_,Def.apply m e ?_,fun _ => Iff.rfl⟩
  intro i
  by_cases g : i=4
  · subst i;simp only [e,update_self];exact .snd _ _
  by_cases h : i=1
  · subst i;simp only [e,update_of_ne g,update_self];exact (Term.snd _ _).fst id
  by_cases f : i=0
  · subst i;simp only [e,update_of_ne g,update_of_ne h,update_self];exact (ident.fst id).fst id
  simp only [e,update_of_ne g,update_of_ne h,update_of_ne f];exact .const _

theorem second_slots [Nonempty U] {P : U → Prop} (h : E2 V {id} P) (r : ℕ) :
    ∃q, Matrix true q ∧ ¬q.free false 3 ∧ ∃f : ℕ → U,
      ∀σ : ℕ → U, (∀i, σ (2*i+6+r)=f i) → SecondQ V q σ=P := by
  classical
  obtain ⟨D,⟨p,m,g,k,t⟩,u⟩ := strict_form.mp h
  let X := fun z : (U × U) × U => z.1.1
  let Y := fun z : (U × U) × U => z.1.2
  let Z := fun z : (U × U) × U => z.2
  have pick (i) : ∃v, g i=X ∨ g i=Y ∨ g i=Z ∨ ∀z, g i z=v := by
    rcases k i with (l|⟨⟨e,c⟩,v⟩)|⟨j,b⟩
    · exact ⟨Classical.arbitrary U,.inr (.inr (.inl l))⟩
    · rcases c with c|⟨⟨a,u⟩,d⟩
      · change e=Prod.snd at c
        subst e
        exact ⟨Classical.arbitrary U,.inr (.inl v.symm)⟩
      obtain rfl : a=id := u
      subst e
      exact ⟨Classical.arbitrary U,.inl v.symm⟩
    exact ⟨j,.inr (.inr (.inr b))⟩
  choose c l using pick
  let s := fun i => if g i=X then 0 else if g i=Y then 1 else if g i=Z then 4 else 2*i+6+r
  obtain ⟨q,n,v,b⟩ := BoundedDef.rename (V:=V) m s (2*width p+7+r) (by
    intro i t
    have := BoundedDef.free_lt t
    unfold s;split_ifs <;> omega)
  refine ⟨q,n,?_,c,fun σ e => ?_⟩
  · intro h
    obtain ⟨i,_,j⟩ := v _ h
    unfold s at j;split_ifs at j <;> omega
  funext x
  apply propext
  refine Iff.trans (exists_congr fun y => forall_congr' fun z => ?_) (u x).symm
  have a : update (update (update σ 0 x) 1 y) 4 z ∘ s = (fun i => g i ((x,y),z)) := by
    funext i
    simp only [comp_apply,s]
    split
    · next v => simp [v,X]
    next v =>
      split
      · next w => simp [w,Y]
      next w =>
        split
        · next h => simp [h,Z]
        next h =>
          rw [update_of_ne (by omega),update_of_ne (by omega),update_of_ne (by omega),e]
          exact ((((l _).resolve_left v).resolve_left w).resolve_left h _).symm
  exact (b _).trans (by rw [a];exact t _)

theorem coupled (w : U) (f g : ℕ → U) :
    ∃σ : ℕ → U, σ 2=w ∧ (∀i, σ (2*i+6+0)=f i) ∧ ∀i, σ (2*i+6+1)=g i := by
  let σ := fun i => if i=2 then w else if i%2=0 then f ((i-6)/2) else g ((i-7)/2)
  refine ⟨σ,by simp [σ],?_,?_⟩
  · intro i
    simp (disch:=omega) only [σ,if_neg,if_pos,show (2*i+6+0-6)/2=i by omega]
  intro i
  simp (disch:=omega) only [σ,if_neg,show (2*i+6+1-7)/2=i by omega]

#print axioms second_slots
end Schema
end
end GapStudy.Separation
