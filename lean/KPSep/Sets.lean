import KPSep.Language

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


/-! Basic closure in the pure membership language. The unpacking
of Basic and of the bounded separation scheme follows HeadBackground
and PacketMin in Phyrion1343/WO-PTO-Lean b4dc246, Apache-2.0.
Only the outer axioms of KP are used here. -/
open Formula

namespace KP
variable (M : KP V)
include M

theorem facts : HeadBackground.Base V := by
  constructor
  · intro x y e
    have q := M.basic _ .ext (update (fun _ => x) 1 y) (fun _ _ => False) (fun _ => trivial)
    simp (disch := decide) only [extensional,real_imp,real_all,real_iffF,Real,bel,
      update_self,update_of_ne] at q
    exact q e
  · intro x y
    have q := M.basic _ .pair (update (fun _ => x) 1 y) (fun _ _ => False) (fun _ => trivial)
    simpa (disch := decide) only [pairAx,real_all,real_iffF,real_alt,Real,bel,Mem,Graph.Double,
      update_self,update_of_ne] using q
  · intro a ne
    have q := M.basic _ .reg (fun _ => a) (fun _ _ => False) (fun _ => trivial)
    simp (disch := decide) only [regAx,Real,real_imp,real_all,update_self,update_of_ne] at q
    exact q ne
  · intro p m f σ
    exact (real_select f).mp (M.basic _ (.sep m f) σ (fun _ _ => False) (fun _ => trivial))

theorem separate {P : U → Prop} (a : U) (p : Def V {id} P) : Separated V a P := by
  obtain ⟨φ,m,e,h,t⟩ := p
  obtain ⟨q,n,f,σ,w,r⟩ := BoundedDef.Def.unary (V:=V) m e h a
  obtain ⟨u,k⟩ := M.facts.sep q n f σ
  exact ⟨u,fun x => (k x).trans (and_congr (by rw [w])
    ((r x).trans (t x)))⟩

theorem union (x : U) : ∃ y, ∀ z, Mem V z y ↔ ∃ t, Mem V t x ∧ Mem V z t := by
  have q := M.basic _ .union (fun _ => x) (fun _ _ => False) (fun _ => trivial)
  simpa (disch := decide) only [unionAx,Real,real_all,real_iffF,bounded,bel,Mem,
    update_self,update_of_ne] using q

theorem merge (x y : U) : ∃ a, ∀ z, Mem V z a ↔ Mem V z x ∨ Mem V z y := by
  obtain ⟨b,f⟩ := M.facts.double x y
  obtain ⟨a,u⟩ := M.union b
  refine ⟨a,fun z => (u z).trans ?_⟩
  constructor
  · rintro ⟨t,p,m⟩
    rcases (f _).mp p with rfl|rfl
    · exact .inl m
    exact .inr m
  rintro (p|p)
  · exact ⟨x,(f _).mpr (.inl rfl),p⟩
  exact ⟨y,(f _).mpr (.inr rfl),p⟩

theorem adjoin (x y : U) : ∃ a, ∀ z, Mem V z a ↔ Mem V z x ∨ z=y := by
  obtain ⟨b,h⟩ := M.facts.double y y
  obtain ⟨a,t⟩ := M.merge x b
  exact ⟨a,fun z => (t z).trans (or_congr Iff.rfl (by rw [h z,or_self]))⟩

theorem empty [Nonempty U] : ∃ a, ∀ z, ¬Mem V z a := by
  obtain ⟨c⟩ := ‹Nonempty U›
  obtain ⟨a,h⟩ := M.separate c (Def.eq ident ident).neg
  exact ⟨a,fun z m => ((h z).mp m).2 rfl⟩

theorem no_self (x : U) : ¬Mem V x x := by
  obtain ⟨u,g⟩ := M.facts.double x x
  have t := (g x).mpr (.inl rfl)
  obtain ⟨z,k,e⟩ := M.facts.regular u ⟨_,t⟩
  obtain rfl := ((g _).mp k).elim id id
  exact fun h => e _ h t

theorem minimal {P : U → Prop} (f : FO V {id} P) (e : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, Mem V y x → ¬P y := by
  by_contra h
  obtain ⟨a,l⟩ := e
  exact M.induction f.neg (fun x ih u => h ⟨x,u,ih⟩) a l

#print axioms separate
#print axioms minimal
end KP

end
end GapStudy.Separation

