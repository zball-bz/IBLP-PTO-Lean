import ZThree.Move

/-! Real labels for objects over a varying certified common stage.
They are allowed to be low definable functions of the inputs. -/
namespace GapStudy.ThreeSort.Local.Obj
open OmegaY.PTO.Gap.SetTree (Term)
open Function Space
variable {M : Model} {D : Basis M}
    {X Y : Type} {Γ : Ctx M X} {Δ : Ctx M Y} {π : Y → X}
    {S T : X → Space D} {x y z : X → Obj D} {P : X → Obj D → Prop} {r : ℕ}

def Address (Γ : Ctx M X) (S : X → Space D) (x : X → Obj D) :=
  ∃ a : ∀ w, (S w).Label, Real Γ (fun w => (a w).val) ∧ ∀ w, place (S w) (a w) = x w

theorem Address.comp (h : Address Γ S x) (m : Map Δ Γ π) : Address Δ (S ∘ π) (x ∘ π) := by
  obtain ⟨a,d,t⟩ := h
  exact ⟨fun w => a (π w),d.comp m,fun _ => t _⟩

theorem Address.up (h : Address Γ S x) (l : Forward Γ S T) : Address Γ T x := by
  obtain ⟨a,d,t⟩ := h
  exact ⟨fun w => move (l.le w) (a w),l.moves d,fun w => (place_move _ _).trans (t _)⟩

theorem Address.atStage (h : Address Γ S x) (w : X) : Inside (S w) (x w) := by
  obtain ⟨a,_,p⟩ := h
  exact ⟨_,p _⟩

theorem Address.fixed {U : Space D} {b : Obj D} (h : Inside U b) :
    Address Γ (fun _ => U) (fun _ => b) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨fun _ => a,.const _,fun _ => rfl⟩

theorem Address.eq (h : Address Γ S x) (l : Address Γ S y) :
    Simple Γ (fun w => x w=y w) := by
  obtain ⟨a,p,e⟩ := h
  obtain ⟨b,q,f⟩ := l
  refine (p.eq q).congr fun w => ?_
  rw [←e,←f,(place_injective _).eq_iff]
  exact Subtype.ext_iff.symm

theorem Address.mem (s : Visible Γ S) (h : Address Γ S x) (l : Address Γ S y) :
    Simple Γ (fun w => mem (x w) (y w)) := by
  obtain ⟨a,p,e⟩ := h
  obtain ⟨b,q,f⟩ := l
  exact (s.model.mem.apply p q).congr fun w => by rw [←e,←f,mem_at]

theorem Address.before (s : Visible Γ S) (h : Address Γ S x) (l : Address Γ S y) :
    Simple Γ (fun w => before (x w) (y w)) := by
  obtain ⟨a,p,e⟩ := h
  obtain ⟨b,q,f⟩ := l
  exact (s.model.lt.apply p q).congr fun w => by rw [←e,←f,before_at]

theorem exHere (s : Visible Γ S)
    (q : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ x, Address Δ (S ∘ π) x → Simple Δ (fun y => P (π y) (x y))) :
    Simple Γ (fun w => ∃ x, Inside (S w) x ∧ P w x) := by
  let A := fun w => ∃ z, ∃ h : (S w).model.has z, P w (place (S w) ⟨z,h⟩)
  have d : Simple Γ A := by
    refine exR ?_
    intro Y Δ π m z t
    refine guard (s.model.has.test m t) ?_
    intro Z Θ ρ n h
    let a := fun w => place (S (π (ρ w))) ⟨z (ρ w),h w⟩
    exact q _ (m.trans n) a ⟨fun w => ⟨_,h w⟩,real (n.real t),fun _ => rfl⟩
  refine d.congr fun w => ⟨?_,?_⟩
  · rintro ⟨z,h,v⟩
    exact ⟨_,⟨_,rfl⟩,v⟩
  rintro ⟨_,⟨⟨z,h⟩,rfl⟩,v⟩
  exact ⟨_,h,v⟩

theorem allHere (s : Visible Γ S)
    (q : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ x, Address Δ (S ∘ π) x → Simple Δ (fun y => P (π y) (x y))) :
    Simple Γ (fun w => ∀ x, Inside (S w) x → P w x) :=
  (exHere (P:=fun w x => ¬ P w x) s (fun _ m x a => (q _ m x a).neg)).neg.congr
    fun _ => by simp

theorem exLocal (s : Visible Γ S)
    (q : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ x, Address Δ (S ∘ π) x → Exist (r+1) Δ (fun y => P (π y) (x y))) :
    Exist (r+1) Γ (fun w => ∃ x, Inside (S w) x ∧ P w x) := by
  let A := fun w => ∃ z, ∃ h : (S w).model.has z, P w (place (S w) ⟨z,h⟩)
  have d : Exist (r+1) Γ A := by
    refine sigR D.B.low.singles ?_
    intro Y Δ π m z t
    refine dguard ((s.model.has.test m t).toDef _ _) ?_
    intro Z Θ ρ n h
    let a := fun w => place (S (π (ρ w))) ⟨z (ρ w),h w⟩
    exact q _ (m.trans n) a ⟨fun w => ⟨_,h w⟩,real (n.real t),fun _ => rfl⟩
  refine d.congr fun w => ⟨?_,?_⟩
  · rintro ⟨z,h,v⟩
    exact ⟨_,⟨_,rfl⟩,v⟩
  rintro ⟨_,⟨⟨z,h⟩,rfl⟩,v⟩
  exact ⟨_,h,v⟩

theorem exClass (s : Visible Γ S)
    (q : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ T, Visible Δ T → Forward Δ (S ∘ π) T →
      ∀ x, Address Δ T x → Exist (r+1) Δ (fun y => P (π y) (x y))) :
    Exist (r+1) Γ (fun w => ∃ x, P w x) := by
  have k : Exist (r+1) Γ (fun w => ∃ T, S w ≤ T ∧ ∃ x, Inside T x ∧ P w x) := by
    refine forwardDef s ?_
    intro Y Δ π m T t h
    refine exLocal t ?_
    intro Z Θ ρ n x a
    exact q _ (m.trans n) _ (t.comp n) (h.comp n) x a
  refine k.congr fun w => ⟨fun ⟨_,_,x,_,h⟩ => ⟨x,h⟩,?_⟩
  rintro ⟨x,h⟩
  obtain ⟨T,l,a⟩ := extend (S w) x
  exact ⟨T,l,x,a,h⟩

#print axioms Address.mem
#print axioms exHere
#print axioms exClass
end GapStudy.ThreeSort.Local.Obj
