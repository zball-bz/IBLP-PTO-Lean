import ZThree.High

/-! Formation and composition of one-block formulas. The inner
quantifier singularity is harmless: finite lists of witnesses
are merged using the pairing theorem. -/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}
    {P Q : X → Prop} {R : X → Obj D → Prop} {j : ℕ}

theorem Rules.exObj (s : Rules W j)
    (p : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Subst W υ τ π →
      ∀ y, Mark W υ y → Grade W false (j+1) υ (fun w => R (π w) (y w))) :
    Grade W false (j+1) τ (fun x => ∃ y, W.has y ∧ R x y) :=
  s.unbound (p _ (.fst W τ) _ (Mark.snd _ _))

theorem Rules.allObj (s : Rules W j)
    (p : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Subst W υ τ π →
      ∀ y, Mark W υ y → Grade W true (j+1) υ (fun w => R (π w) (y w))) :
    Grade W true (j+1) τ (fun x => ∀ y, W.has y → R x y) :=
  s.all_unbound (p _ (.fst W τ) _ (Mark.snd _ _))

theorem oneEx
    (p : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Subst W υ τ π →
      ∀ y, Mark W υ y → Grade W false 1 υ (fun w => R (π w) (y w))) :
    Grade W false 1 τ (fun x => ∃ y, W.has y ∧ R x y) := (Rules.base W).exObj p

theorem oneAll
    (p : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Subst W υ τ π →
      ∀ y, Mark W υ y → Grade W true 1 υ (fun w => R (π w) (y w))) :
    Grade W true 1 τ (fun x => ∀ y, W.has y → R x y) := (Rules.base W).allObj p

def Delta (W : Scope D) (i : ℕ) (τ : Input D X) (P : X → Prop) :=
  ∀ b, Grade W b i τ P

theorem Plain.delta (p : Plain W τ P) (i : ℕ) : Delta W i τ P := fun b => p.grade b i

theorem Delta.comp (d : Delta W j τ P) (m : Subst W υ τ π) : Delta W j υ (P ∘ π) :=
  fun b => (d b).comp m

theorem Delta.congr (d : Delta W j τ P) (h : ∀ x, Active W τ x → (P x ↔ Q x)) :
    Delta W j τ Q := fun b => (d b).congr h

theorem Delta.neg (p : Delta W j τ P) : Delta W j τ (fun x => ¬P x) := by
  intro b
  have q := (p (!b)).neg
  rw [Bool.not_not] at q
  exact q

theorem Delta.and (p : Delta W j τ P) (s : Rules W j) (q : Delta W j τ Q) :
    Delta W j τ (fun x => P x ∧ Q x) := fun b => s.both (p b) (q b)

theorem Delta.or (p : Delta W j τ P) (s : Rules W j) (q : Delta W j τ Q) :
    Delta W j τ (fun x => P x ∨ Q x) := fun b => s.either (p b) (q b)

theorem Delta.imp (p : Delta W j τ P) (s : Rules W j) (q : Delta W j τ Q) :
    Delta W j τ (fun x => P x → Q x) :=
  (p.neg.or s q).congr fun _ _ => by tauto

theorem Delta.iff (p : Delta W j τ P) (s : Rules W j) (q : Delta W j τ Q) :
    Delta W j τ (fun x => P x ↔ Q x) :=
  ((p.imp s q).and s (q.imp s p)).congr fun _ _ => iff_iff_implies_and_implies.symm

#print axioms oneEx
#print axioms Delta.and
end GapStudy.ThreeSort.Local.Obj
