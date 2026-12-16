import KPSep.Negative

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


namespace E2

theorem first (d : E2 V Γ P) : FO V Γ P :=
  let ⟨_,m,e⟩ := d
  m.first.some.congr fun _ => (e _).symm

theorem comp (d : E2 V Γ P) (m : Map Δ Γ π) : E2 V Δ (P ∘ π) :=
  let ⟨_,p,e⟩ := d
  ⟨_,p.comp (extend_map m),fun _ => e _⟩

theorem of_pos [Nonempty U] (p : E1 V Γ P) : E2 V Γ P :=
  let ⟨_,r,k⟩ := p
  ⟨_,A1.bounded r,k⟩

theorem of_neg [Nonempty U] (p : A1 V Γ P) : E2 V Γ P :=
  ⟨_,p.comp (Map.fst Γ id),fun _ => ⟨fun a => ⟨Classical.arbitrary U,a⟩,fun h => h.choose_spec⟩⟩

variable (M : KP V)
include M

theorem exists' {R : X → U → Prop} (p : E2 V (up Γ id) (fun z => R z.1 z.2)) :
    E2 V Γ (fun x => ∃ y, R x y) := by
  obtain ⟨A,d,h⟩ := p
  have u : A1 V (up Γ id) (fun z => ∃ y, Mem V y z.2 ∧
      ∃ w, Mem V w z.2 ∧ A ((z.1,y),w)) := by
    refine A1.below_some M (.snd _ _) (A1.below_some M ((Term.snd _ id).fst _) ?_)
    exact d.comp (π:=fun z : ((X × U) × U) × U => ((z.1.1.1,z.1.2),z.2))
      (join_map ((Map.fst Γ id).trans ((Map.fst _ id).trans (Map.fst _ id)))
        ((Term.snd _ id).fst id) (.snd _ _))
  refine ⟨_,u,fun x => ?_⟩
  constructor
  · rintro ⟨y,t⟩
    obtain ⟨w,f⟩ := (h (x,y)).mp t
    obtain ⟨b,e⟩ := M.facts.double y w
    exact ⟨b,y,(e _).mpr (.inl rfl),w,(e _).mpr (.inr rfl),f⟩
  rintro ⟨_,y,_,w,_,f⟩
  exact ⟨y,(h (x,y)).mpr ⟨w,f⟩⟩

theorem and (p : E2 V Γ P) (q : E2 V Γ Q) : E2 V Γ (fun x => P x ∧ Q x) := by
  obtain ⟨R,u,e⟩ := p
  obtain ⟨S,v,k⟩ := q
  have box {C : X × U → Prop} (h : A1 V (up Γ id) C) :
      A1 V (up Γ id) (fun z => ∃ y, Mem V y z.2 ∧ C (z.1,y)) :=
    A1.below_some M (.snd _ _) (h.comp (π:=fun z : (X × U) × U => (z.1.1,z.2))
      (add_map ((Map.fst Γ id).trans (Map.fst _ id)) (.snd _ _)))
  refine ⟨_,(box u).and M (box v),fun x => ?_⟩
  dsimp only
  rw [e,k]
  constructor
  · rintro ⟨⟨a,t⟩,⟨b,r⟩⟩
    obtain ⟨w,h⟩ := M.facts.double a b
    exact ⟨w,⟨a,(h _).mpr (.inl rfl),t⟩,b,(h _).mpr (.inr rfl),r⟩
  rintro ⟨_,⟨a,_,t⟩,b,_,r⟩
  exact ⟨⟨_,t⟩,_,r⟩

#print axioms and
#print axioms exists'
end E2

end
end GapStudy.Separation
