import KPLevels.Class

/-! Bounded separation in the inner class. Only finitely many
parameters of any particular matrix have to be in one level. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse Formula

def lmap (V : Relation U) : Obj V ↪ U := ⟨Subtype.val,Subtype.val_injective⟩

theorem Core.down_map (H : Core V) [Nonempty U] (y : Obj V) (z : U) (m : Mem V z (lmap V y)) :
    ∃ x : Obj V, lmap V x=z := ⟨⟨z,y.property.down H.kp m⟩,rfl⟩

theorem Core.absolute (H : Core V) [Nonempty U] {p : Formula} (m : Matrix true p)
    {σ : ℕ → Obj V} {ρ : ℕ → U} (e : ∀i, (σ i).val=ρ i)
    (ζ : ℕ → Obj V → Prop) :
    p.Real (inL V) (fun _ => True) σ ζ ↔ EdgeCode.Sat V p ρ :=
  m.absolute (lmap V) (fun _ _ => Iff.rfl) H.down_map e

theorem Core.support (H : Core V) [Nonempty U] (σ : ℕ → Obj V) (n : ℕ) :
    ∃i a, RealLevel V i a ∧ ∀j, j<n → Mem V (σ j).val a := by
  induction n with
  | zero =>
    obtain ⟨_,e,_⟩ := H.kp.layers H.ord
    exact ⟨_,_,e,fun _ k => (Nat.not_lt_zero _ k).elim⟩
  | succ n ih =>
    obtain ⟨_,_,e,f⟩ := ih
    obtain ⟨_,_,g,m⟩ := (σ n).property
    obtain ⟨_,_,r,u,v⟩ := e.common H.kp g
    refine ⟨_,_,r,?_⟩
    intro j k
    by_cases h : j=n
    · subst j;exact v _ m
    exact u _ (f _ (by omega))

theorem Core.bounded_separation (H : Core V) [Nonempty U] {p : Formula} (m : Matrix true p)
    (σ : ℕ → Obj V) (ζ : ℕ → Obj V → Prop) :
    ∃ b, ∀x, Mem (inL V) x b ↔ Mem (inL V) x (σ 1) ∧
      p.Real (inL V) (fun _ => True) (update σ 0 x) ζ := by
  obtain ⟨i,a,s,u⟩ := H.support σ (width p+2)
  have tr := (s.cumulative H.kp).1
  have c := u 1 (by omega)
  obtain ⟨_,b,_,v,k⟩ := s.succ H.kp
  let τ (j : ℕ) : Option (Inside V a) :=
    if j=0 then none else if h : j<width p+2 then some ⟨_,u j h⟩ else none
  have q : Matrix false (.and (bel 0 1) p) := .both (.mem _ _) (HeadBackground.weaken m)
  obtain ⟨g,t,e⟩ := k.define H q τ
  have eq (x : Inside V a) :
      EdgeCode.Sat (inner V a) p (fun j => (τ j).getD x) ↔
      p.Real (inL V) (fun _ => True) (update σ 0 ⟨x.val,s.inside x.property⟩) ζ := by
    let E : Inside V a ↪ Obj V := {
      toFun := fun i => ⟨i.val,s.inside i.property⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (fun u : Obj V => u.val) h) }
    let ρ := fun j => (τ j).getD x
    refine (m.absolute (σ:=ρ) (ρ:=E ∘ ρ) (T:=inL V) (E:=fun _ => True)
      (θ:=ζ) E (fun _ _ => Iff.rfl) ?_ (fun _ => rfl)).trans ?_
    · intro y z h
      exact ⟨⟨z.val,tr _ y.property _ h⟩,Subtype.ext rfl⟩
    apply (Ren.identity p).transfer _ (fun _ _ => rfl)
    intro j h
    by_cases f : j=0
    · subst j;rfl
    have l := BoundedDef.free_lt h
    apply Subtype.ext
    have r : j<width p+2 := by omega
    simp only [id_eq,comp_apply,ρ,τ,if_neg f,dif_pos r,update_of_ne f]
    rfl
  refine ⟨⟨g,v.inside t⟩,fun x => (e _).trans ?_⟩
  have j (y : Inside V a) : (τ 1).getD y = ⟨(σ 1).val,c⟩ := by simp (disch:=omega) [τ]
  constructor
  · rintro ⟨y,r,h,q⟩
    change Mem V y.val ((τ 1).getD y).val at h
    rw [j] at h
    have l : (⟨y.val,s.inside y.property⟩ : Obj V)=x := Subtype.ext r
    exact ⟨show Mem V x.val (σ 1).val from r ▸ h,l ▸ (eq y).mp q⟩
  rintro ⟨h,q⟩
  let y : Inside V a := ⟨x.val,tr _ c _ h⟩
  refine ⟨y,rfl,?_,(eq y).mpr q⟩
  change Mem V y.val ((τ 1).getD y).val
  rw [j];exact h

#print axioms Core.bounded_separation
end
end GapStudy.Separation
