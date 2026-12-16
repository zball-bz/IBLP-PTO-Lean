import KPLevels.Represent

/-! Comprehension over any single level, with an arbitrary fixed
finite set of parameters. An absent parameter denotes the new
candidate member, even if the underlying level is empty. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse Truth Formula

namespace Core
variable (H : Core V)
include H

theorem place (r : RowTest V a d t) (τ : ℕ → Option (Inside V a)) (k : ℕ) :
    ∃v n, Mem V v d ∧ Graph.OnDomain V v n ∧ FiniteOrd V n ∧
      ∃σ : ℕ → U, ∀i, i<k → ∀ x, τ i=some x →
        Mem V (σ i) n ∧ Graph.Entry V v (σ i) x.val := by
  induction k with
  | zero =>
    obtain ⟨v,n,e,m,l⟩ := Truth.start r
    exact ⟨v,n,e,m,l,fun _ => n,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨v,n,e,m,l,σ,f⟩ := ih
    cases q : τ k with
    | none =>
      refine ⟨v,n,e,m,l,σ,?_⟩
      intro i h x p
      have j : i<k := by
        by_contra! hy
        obtain rfl : i=k := by omega
        rw [q] at p;cases p
      exact f _ j _ p
    | some y =>
      obtain ⟨b,h,s⟩ := r.1.2.2 _ e _ y.property
      obtain ⟨w,j,p⟩ := kp_finite_succ H l
      refine ⟨b,w,h,kp_push_length H r h m j s,p,update σ k n,?_⟩
      intro i t x u
      by_cases h : i=k
      · subst i
        obtain rfl := Option.some.inj (q.symm.trans u)
        rw [update_self]
        exact ⟨(j _).mpr (.inr rfl),(s.kp_entry H m).mpr (.inr ⟨rfl,rfl⟩)⟩
      rw [update_of_ne h]
      obtain ⟨w,c⟩ := f i (by omega) x u
      exact ⟨(j _).mpr (.inl w),(s.kp_entry H m).mpr (.inl c)⟩

theorem define (r : RowTest V a d t) (next : Levels.Def V (tests V) b a d t)
    {q : Formula} (m : Matrix false q) (τ : ℕ → Option (Inside V a)) :
    ∃g, Mem V g b ∧ ∀ z, Mem V z g ↔ ∃x : Inside V a, x.val=z ∧
      EdgeCode.Sat (inner V a) q (fun i => (τ i).getD x) := by
  obtain ⟨v,n,e,h,l,σ,f⟩ := H.place r τ (width q)
  obtain ⟨w,j,p⟩ := kp_finite_succ H l
  let arg := fun i => if i<width q then τ i else none
  let code := fun i => if (arg i).isSome then σ i else n
  let env := fun x i => (arg i).getD x
  have good (i y) (u : arg i=some y) : Mem V (σ i) n ∧ Graph.Entry V v (σ i) y.val := by
    have k : i < width q := by
      by_contra k
      simp [arg,k] at u
    exact f _ k y (by simpa [arg,k] using u)
  obtain ⟨F,k,u⟩ := kp_represent H r m w p code (by
    intro i
    apply (j _).mpr
    cases t : arg i with
    | none => simp [code,t]
    | some y => exact .inl (by simpa [code,t] using (good i y t).1))
  obtain ⟨g,y,o⟩ := next.2 F v ⟨e,n,w,h,j,k⟩
  have eval (x : Inside V a) (s) (l : Mem V s d) (a0 : Val.Append V v x.val s) :
      Graph.Entry V t F s ↔ EdgeCode.Sat (inner V a) q (fun i => (τ i).getD x) := by
    have fit : Truth.Match V a s code (env x) := by
      intro i
      apply (a0.kp_entry H h).mpr
      cases t : arg i with
      | none => simp [code,env,t]
      | some b => exact .inl (by simpa [code,env,t] using (good i b t).2)
    refine (u s l (kp_push_length H r l h j a0) _ fit).trans ?_
    apply (Ren.identity q).transfer _ (fun _ _ => rfl)
    intro i l
    simp [env,arg,BoundedDef.free_lt l]
  refine ⟨g,y,?_⟩
  intro z
  rw [o]
  constructor
  · rintro ⟨h,s,l,p,k⟩
    exact ⟨⟨z,h⟩,rfl,(eval ⟨z,h⟩ _ l p).mp k⟩
  rintro ⟨x,rfl,b0⟩
  obtain ⟨s,y,t⟩ := r.1.2.2 _ e _ x.property
  exact ⟨x.property,s,y,t,(eval x _ y t).mpr b0⟩

#print axioms define
end Core
end
end GapStudy.Separation
