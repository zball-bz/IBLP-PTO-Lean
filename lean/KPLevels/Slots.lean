import KPLevels.Logic

/-! Reserve two slots for the induction scheme and four for
collection. Every bounded binary relation, and every first-order
unary property, has a representative with these conventions. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Formula EdgeCode

theorem induction_slots [Nonempty U] {P : U → Prop} (e : FO V {id} P) :
    ∃p, Matrix false p ∧ ¬p.free false 1 ∧ ∃σ : ℕ → U,
      ∀x, Sat V p (update σ 0 x) ↔ P x := by
  classical
  obtain ⟨q,m,f,k,r⟩ := e.encoded
  have pick (i) : ∃u, f i=id ∨ ∀x, f i x=u := by
    rcases k i with p|⟨a,h⟩
    · exact ⟨Classical.arbitrary U,.inl p⟩
    exact ⟨a,.inr h⟩
  choose c a using pick
  let d := fun i => if f i=id then 0 else i+2
  obtain ⟨p,l,t,v⟩ := HeadClock.OldDef.renameOld m d (width q+3) (by
    intro i h
    have := BoundedDef.free_lt h
    unfold d;split <;> omega)
  let env := fun i => c (i-2)
  refine ⟨p,l,?_,env,fun x => (v _).trans ?_⟩
  · intro h
    obtain ⟨i,_,s⟩ := t _ h
    unfold d at s;split at s <;> omega
  have h : update env 0 x ∘ d = fun i => f i x := by
    funext i
    simp only [comp_apply,d]
    split
    · next p => simp [p]
    next p =>
      rw [update_of_ne (by omega)]
      simp only [env,Nat.add_sub_cancel]
      exact ((a _).resolve_left p x).symm
  rw [h];exact r _

theorem collection_slots {P : U × U → Prop} (e : Def V (up {id} id) P) (a : U) :
    ∃p, Matrix true p ∧ ¬p.free false 3 ∧ ∃σ : ℕ → U, σ 2=a ∧
      ∀ x y, Sat V p (update (update σ 0 x) 1 y) ↔ P (x,y) := by
  classical
  obtain ⟨q,m,f,k,r⟩ := e
  have pick (i) : ∃u, f i=Prod.fst ∨ f i=Prod.snd ∨ ∀x, f i x=u := by
    rcases k i with (l|⟨⟨g,h⟩,s⟩)|⟨u,l⟩
    · exact ⟨a,.inr (.inl l)⟩
    · obtain rfl : g=id := h
      exact ⟨a,.inl s.symm⟩
    exact ⟨_,.inr (.inr l)⟩
  choose c b using pick
  let d := fun i => if f i=Prod.fst then 0 else if f i=Prod.snd then 1 else i+4
  obtain ⟨p,l,t,v⟩ := BoundedDef.rename (V:=V) m d (width q+5) (by
    intro i h
    have := BoundedDef.free_lt h
    unfold d;split_ifs <;> omega)
  let env := fun i => if i=2 then a else c (i-4)
  refine ⟨p,l,?_,env,by simp [env],fun x y => (v _).trans ?_⟩
  · intro h
    obtain ⟨i,_,s⟩ := t _ h
    unfold d at s;split_ifs at s <;> omega
  have h : update (update env 0 x) 1 y ∘ d = fun i => f i (x,y) := by
    funext i
    simp only [comp_apply,d]
    split
    · next p => simp [p]
    next p =>
      split
      · next k => simp [k]
      next k =>
        rw [update_of_ne (by omega),update_of_ne (by omega)]
        simp (disch:=omega) only [env,if_neg,Nat.add_sub_cancel]
        exact (((b _).resolve_left p).resolve_left k _).symm
  rw [h];exact r _

#print axioms induction_slots
#print axioms collection_slots
end
end GapStudy.Separation
