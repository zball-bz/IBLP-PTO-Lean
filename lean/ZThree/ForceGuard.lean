import ZThree.ForceBind

/-! A guard can narrow the family of admissible assignments before
proving representability of its consequent. The output is still
one fixed formula, interpreted on every assignment of the old family.
-/
namespace GapStudy.ThreeSort.Local.Obj.Engine
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D}
    {Γ Δ : Context W K P G} {π : Δ.domain → Γ.domain}
    {R S : Γ.domain → Obj D → Prop} {Q V : Γ.domain → Prop}

def Context.restrict (Γ : Context W K P G) (Q : Γ.domain → Prop) : Context W K P G where
  domain := {x // Q x}
  keys := Γ.keys
  site x := Γ.site x.val
  read x := Γ.read x.val
  inside x := Γ.inside x.val

theorem Pull.restrict (Γ : Context W K P G) (Q : Γ.domain → Prop) :
    Pull (Γ.restrict Q) Γ (fun z => z.val) :=
  ⟨fun _ => rfl,fun i => ⟨i,fun _ => rfl⟩⟩

theorem Static.extend (t : Represents (Γ.restrict Q) (fun u => R u.val)) :
    ∃ A, Represents Γ A ∧ ∀ u, Q u → ∀ p, (Γ.site u).valid p → (A u p ↔ R u p) := by
  obtain ⟨φ,h⟩ := t
  exact ⟨fun u p => (Γ.site u).read (Γ.read u) p φ,⟨φ,fun _ _ _ => Iff.rfl⟩,
    fun _ q _ v => h ⟨_,q⟩ _ v⟩

theorem Static.then_do (r : Static Γ Q) (t :
    ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
      (∀ z, Q (π z)) → Represents Δ (fun z => R (π z))) :
    Represents Γ (fun u p => Q u ∧ R u p) := by
  obtain ⟨A,h,l⟩ := Static.extend (R:=R) (t _ (Pull.restrict Γ Q) fun z => z.property)
  exact Represents.congr (Represents.and r h) fun u p v =>
    and_congr_right fun q => l u q p v

theorem Static.guard (r : Static Γ Q) (t :
    ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
      (∀ z, Q (π z)) → Represents Δ (fun z => R (π z))) :
    Represents Γ (fun u p => Q u → R u p) := by
  obtain ⟨A,h,l⟩ := Static.extend (R:=R) (t _ (Pull.restrict Γ Q) fun z => z.property)
  exact Represents.congr (Static.imp r h) fun u p v =>
    forall_congr' fun q => l u q p v

theorem Static.both (r : Static Γ Q) (t :
    ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
      (∀ z, Q (π z)) → Static Δ (fun z => V (π z))) :
    Static Γ (fun u => Q u ∧ V u) :=
  r.then_do (R:=fun u _ => V u) t

theorem Static.assumeThen (r : Static Γ Q) (t :
    ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
      (∀ z, Q (π z)) → Static Δ (fun z => V (π z))) :
    Static Γ (fun u => Q u → V u) :=
  r.guard (R:=fun u _ => V u) t

#print axioms Static.then_do
#print axioms Static.guard
end GapStudy.ThreeSort.Local.Obj.Engine
