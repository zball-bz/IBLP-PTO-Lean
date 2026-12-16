import ZThree.BoundedCollection

/-!
Observable variables, parameters and substitutions on the common
object class. Predicates need only agree at assignments whose
observable variables belong to the selected universe.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
open OmegaY.PTO.Gap.Thin.BoundedDef (up)
variable {M : Model} {D : Basis M} {W U V : Scope D}
    {X Y Z : Type} {τ : Input D X} {υ : Input D Y} {κ : Input D Z}
    {π : Y → X} {ρ : Z → Y} {f : X → Obj D} {g : Y → Obj D}
    {x : X} {y : Y} {z : Obj D}

def Within (W U : Scope D) := ∀ ⦃x⦄, W.has x → U.has x

theorem Within.refl (W : Scope D) : Within W W := fun _ p => p
theorem Within.trans (a : Within W U) (b : Within U V) : Within W V := fun _ p => b (a p)
theorem Within.full (W : Scope D) : Within W .all := fun _ _ => trivial
theorem Within.limits {S T : Space D} {s : Limit S} {t : Limit T} (h : S ≤ T) :
    Within (.atLimit S s) (.atLimit T t) := fun _ p => Inside.up p h

abbrev extra (τ : Input D X) : Input D (X × Obj D) := up τ id

def Active (W : Scope D) (τ : Input D X) (x : X) := ∀ f ∈ τ, W.has (f x)

def Subst (W : Scope D) (υ : Input D Y) (τ : Input D X) (π : Y → X) :=
  ∀ f ∈ τ, Mark W υ (f ∘ π)

theorem Mark.widen (a : Mark W τ f) (l : Within W U) : Mark U τ f :=
  a.imp_right fun ⟨x,h,e⟩ => ⟨x,l h,e⟩

theorem Mark.active (a : Mark W τ f) (l : Active W τ x) : W.has (f x) := by
  rcases a with p|⟨z,h,e⟩
  · exact l _ p
  rw [e];exact h

theorem Subst.widen (a : Subst W υ τ π) (l : Within W U) : Subst U υ τ π :=
  fun _ h => (a _ h).widen l

theorem Subst.pull (a : Subst W υ τ π) (h : Mark W τ f) : Mark W υ (f ∘ π) :=
  h.elim (a f) fun ⟨v,p,t⟩ => .inr ⟨v,p,fun _ => t _⟩

theorem Subst.refl (W : Scope D) (τ : Input D X) : Subst W τ τ id :=
  fun _ h => .inl h

theorem Route.subst (a : Route υ τ π) (W : Scope D) : Subst W υ τ π :=
  fun _ h => .inl (a h)

theorem Subst.trans (a : Subst W υ τ π) (b : Subst W κ υ ρ) : Subst W κ τ (π ∘ ρ) :=
  fun f h => b.pull (a f h)

theorem Subst.active (a : Subst W υ τ π) (p : Active W υ y) : Active W τ (π y) :=
  fun f h => (a f h).active p

theorem Subst.bind (a : Subst W υ τ π) (p : Mark W υ g) :
    Subst W υ (extra τ) (fun y => (π y,g y)) := by
  rintro _ (rfl|⟨u,rfl⟩)
  · exact p
  exact a _ u.property

theorem Subst.fst (W : Scope D) (τ : Input D X) : Subst W (extra τ) τ Prod.fst :=
  (Route.fst τ).subst W

theorem Subst.up (a : Subst W υ τ π) :
    Subst W (extra υ) (extra τ) (fun w => (π w.1,w.2)) :=
  (a.trans (Subst.fst _ _)).bind (Mark.snd W υ)

theorem Subst.constant (a : Active W τ x) (υ : Input D Y) :
    Subst W υ τ (fun _ => x) := fun _ h => Mark.const (a _ h)

theorem Subst.one (a : Mark W τ f) : Subst W τ (OneArg D) f := by
  rintro _ rfl
  exact a

theorem Subst.two {g : X → Obj D} (a : Mark W τ f) (b : Mark W τ g) :
    Subst W τ (TwoArgs D) (fun x => (f x,g x)) := by
  rintro _ (rfl|rfl)
  · exact a
  exact b

theorem Active.extra (a : Active W τ x) (p : W.has z) :
    Active W (Obj.extra τ) (x,z) := by
  rintro _ (rfl|⟨u,rfl⟩)
  · exact p
  exact a _ u.property

theorem Active.one {x : Obj D} (p : W.has x) : Active W (OneArg D) x := by
  rintro _ rfl
  exact p

theorem Active.two {x y : Obj D} (p : W.has x) (q : W.has y) :
    Active W (TwoArgs D) (x,y) := by
  rintro _ (rfl|rfl)
  · exact p
  exact q

theorem Active.full (τ : Input D X) (x : X) : Active .all τ x := fun _ _ => trivial

#print axioms Subst.up
end GapStudy.ThreeSort.Local.Obj
