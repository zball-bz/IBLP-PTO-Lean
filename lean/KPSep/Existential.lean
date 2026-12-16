import KPSep.Compare

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


/-! Single-witness normal forms. The matrix under the existential
quantifier stays bounded, including when two witnesses are
combined. -/
theorem empty_map (Γ : Set (X → U)) (x : X) : Map Δ Γ (fun _ => x) :=
  fun t _ => Term.const (t x)

theorem join_map {π : Y → X} (m : Map Δ Γ π) {k : Y → U} (t : Term Δ k)
    {l : Y → U} (u : Term Δ l) : Map Δ (up (up Γ id) id) (fun z => ((π z,k z),l z)) :=
  add_map (add_map m t) u

theorem package {P : X × U → Prop} (p : Def V (up Γ id) P) :
    Def V (up Γ id) (fun z => ∃ y, Mem V y z.2 ∧ P (z.1,y)) := by
  refine dSome (.snd _ _) ?_
  exact p.comp (fun z : (X × U) × U => (z.1.1,z.2))
    (add_map ((Map.fst Γ id).trans (Map.fst _ id)) (.snd _ _))

namespace E1

theorem bounded [Nonempty U] (p : Def V Γ P) : E1 V Γ P :=
  ⟨_,p.fst id,fun _ => ⟨fun h => ⟨Classical.arbitrary U,h⟩,fun h => h.choose_spec⟩⟩

theorem congr (p : E1 V Γ P) (h : ∀ x, P x ↔ Q x) : E1 V Γ Q :=
  (funext fun x => propext (h x)) ▸ p

theorem comp (p : E1 V Γ P) (m : Map Δ Γ π) : E1 V Δ (P ∘ π) := by
  obtain ⟨_,u,d⟩ := p
  exact ⟨_,u.comp _ (extend_map m),fun _ => d _⟩

theorem fst (p : E1 V Γ P) : E1 V (up Γ id) (fun z => P z.1) :=
  p.comp (Map.fst Γ id)

theorem first (p : E1 V Γ P) : FO V Γ P := by
  obtain ⟨_,u,d⟩ := p
  exact (FO.small u).some.congr fun _ => (d _).symm

theorem some {P : X → U → Prop} (p : Def V (up Γ id) (fun z => P z.1 z.2)) :
    E1 V Γ (fun x => ∃ y, P x y) := ⟨_,p,fun _ => Iff.rfl⟩

theorem and (M : KP V) (p : E1 V Γ P) (q : E1 V Γ Q) :
    E1 V Γ (fun x => P x ∧ Q x) := by
  obtain ⟨_,u,e⟩ := p
  obtain ⟨_,v,k⟩ := q
  refine ⟨_,(package u).and (package v),fun x => ?_⟩
  dsimp only
  rw [e,k]
  constructor
  · rintro ⟨⟨a,t⟩,⟨b,r⟩⟩
    obtain ⟨w,h⟩ := M.facts.double a b
    exact ⟨w,⟨a,(h _).mpr (.inl rfl),t⟩,b,(h _).mpr (.inr rfl),r⟩
  rintro ⟨_,⟨a,_,t⟩,b,_,r⟩
  exact ⟨⟨_,t⟩,_,r⟩

theorem or (M : KP V) (p : E1 V Γ P) (q : E1 V Γ Q) :
    E1 V Γ (fun x => P x ∨ Q x) := by
  obtain ⟨_,u,e⟩ := p
  obtain ⟨_,v,k⟩ := q
  refine ⟨_,(package u).or (package v),fun x => ?_⟩
  dsimp only
  rw [e,k]
  constructor
  · rintro (⟨a,t⟩|⟨a,t⟩)
    · exact ⟨_,.inl ⟨a,(M.facts.mem a a _).mpr (.inl rfl),t⟩⟩
    exact ⟨_,.inr ⟨a,(M.facts.mem a a _).mpr (.inl rfl),t⟩⟩
  rintro ⟨_,(⟨a,_,t⟩|⟨a,_,t⟩)⟩
  · exact .inl ⟨a,t⟩
  exact .inr ⟨a,t⟩

theorem exists' {P : X → U → Prop} (M : KP V) (p : E1 V (up Γ id) (fun z => P z.1 z.2)) :
    E1 V Γ (fun x => ∃ y, P x y) := by
  obtain ⟨R,d,h⟩ := p
  let W := up Γ id
  have u : Def V W (fun z => ∃ y, Mem V y z.2 ∧ ∃ w, Mem V w z.2 ∧ R ((z.1,y),w)) := by
    refine dSome (.snd _ _) (dSome ((Term.snd _ id).fst _) ?_)
    exact d.comp (fun z : ((X × U) × U) × U => ((z.1.1.1,z.1.2),z.2))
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

#print axioms exists'
#print axioms and
end E1

end
end GapStudy.Separation
