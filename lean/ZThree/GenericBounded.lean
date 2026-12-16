import ZThree.GenericLocal

/-! Bounded quantification in the generic reading. An existential
is represented by the union of the ground names of its alternatives.
Taking this union as a predicate is enough for generic truth. -/
namespace GapStudy.ThreeSort.Local.Obj.Generic
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G p q a : Obj D} {v : Generic W K P}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}
    {R : X → Obj D → Prop} {b x y : X → Obj D}

theorem Supported.some (c : Bool) (t : Mark W τ b)
    (s : v.Supported (extra τ) (fun z => R z.1 z.2)) :
    v.Supported τ (fun u => ∃ y, Part c y (b u) ∧ R u y) := by
  obtain ⟨F,d,h⟩ := s
  refine ⟨fun u p => ∃ y, Part c y (b u) ∧ F (u,y) p,?_,?_⟩
  · refine Delta.exPart v.rules c t.fst ?_
    intro Y υ π m y q
    exact d.comp ((((Subst.fst _ _).trans m).bind q).bind (m.pull (Mark.snd _ _)))
  intro u a
  have z := fun y (m : Part c y (b u)) =>
    h (u,y) (a.extra (Scope.lower (t.active a) (part_prior m)))
  exact ⟨fun _ j ⟨_,l,k⟩ _ e => ⟨_,l,(z _ l).1 _ j k _ e⟩,
    v.witness.trans (exists_congr fun y => and_congr_right fun m => (z y m).2)⟩

theorem Supported.every (c : Bool) (t : Mark W τ b)
    (s : v.Supported (extra τ) (fun z => R z.1 z.2)) :
    v.Supported τ (fun u => ∀ y, Part c y (b u) → R u y) :=
  (Supported.some (R:=fun u y => ¬R u y) c t s.neg).neg.congr fun _ _ => by simp

theorem Supported.existsPart (c : Bool) (t : Mark W τ b)
    (s : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Subst W υ τ π →
      ∀ y, Mark W υ y → v.Supported υ (fun w => R (π w) (y w))) :
    v.Supported τ (fun u => ∃ y, Part c y (b u) ∧ R u y) :=
  Supported.some c t (s _ (Subst.fst _ _) _ (Mark.snd _ _))

theorem Supported.forallPart (c : Bool) (t : Mark W τ b)
    (s : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Subst W υ τ π →
      ∀ y, Mark W υ y → v.Supported υ (fun w => R (π w) (y w))) :
    v.Supported τ (fun u => ∀ y, Part c y (b u) → R u y) :=
  Supported.every c t (s _ (Subst.fst _ _) _ (Mark.snd _ _))

def marking (v : Generic W K P) (φ : Query) (b i x : Obj D) :=
  v.TrueAt (Clock.Gamma W K P G φ b i x)

theorem gamma (v : Generic W K P) (H : Gauge W K P G) (φ : Query)
    (a : Mark W τ b) (i : Mark W τ x) (k : Mark W τ y) :
    v.Supported τ (fun z => v.marking (G:=G) φ (b z) (x z) (y z)) :=
  v.stated (Clock.gamma_delta H φ a.fst i.fst k.fst (Mark.snd _ _))
    fun _ h => (Clock.gamma_regular H φ (a.active h) _ _).keep

#print axioms Supported.every
#print axioms gamma
end GapStudy.ThreeSort.Local.Obj.Generic
