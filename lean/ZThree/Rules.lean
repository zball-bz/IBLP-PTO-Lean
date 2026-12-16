import ZThree.ClassRead

/-! The three induction targets at a given level: conjunction,
bounded projection, and separation. Complements handle the dual
operators. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {f : X → Obj D} {P Q : X → Prop} {r : ℕ} {b : Bool}
    {R : X → Obj D → Prop}

structure Rules (W : Scope D) (r : ℕ) : Prop where
  both : ∀ {X : Type} {τ : Input D X} {P Q : X → Prop} {b : Bool},
    Grade W b r τ P → Grade W b r τ Q → Grade W b r τ (fun x => P x ∧ Q x)
  some : ∀ {X : Type} {τ : Input D X} {R : X → Obj D → Prop} {b : Bool}
    (c : Bool) {f}, Mark W τ f → Grade W b r (extra τ) (fun w => R w.1 w.2) →
    Grade W b r τ (fun x => ∃ y, Part c y (f x) ∧ R x y)
  sep : ∀ {P : Obj D → Prop} {b : Bool} {a}, Grade W b r (OneArg D) P →
    W.has a → Slice W a P

def Collection (W : Scope D) (r : ℕ) :=
  ∀ ⦃R : Obj D → Obj D → Prop⦄ ⦃a : Obj D⦄,
    Grade W true r (TwoArgs D) (fun w => R w.1 w.2) → W.has a → Collects W a R

theorem Rules.either (s : Rules W r) (p : Grade W b r τ P) (q : Grade W b r τ Q) :
    Grade W b r τ (fun x => P x ∨ Q x) :=
  Grade.flip ((s.both p.neg q.neg).congr fun _ _ => by tauto)

theorem Rules.every (s : Rules W r) (c : Bool) (h : Mark W τ f)
    (p : Grade W b r (extra τ) (fun w => R w.1 w.2)) :
    Grade W b r τ (fun x => ∀ y, Part c y (f x) → R x y) :=
  Grade.flip ((s.some (R:=fun x y => ¬R x y) c h p.neg).congr fun _ _ => by simp)

theorem Rules.existsPart (s : Rules W r) (c : Bool) (h : Mark W τ f)
    (q : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Subst W υ τ π →
      ∀ y, Mark W υ y → Grade W b r υ (fun w => R (π w) (y w))) :
    Grade W b r τ (fun x => ∃ y, Part c y (f x) ∧ R x y) :=
  s.some c h (q _ (Subst.fst _ _) _ (Mark.snd _ _))

theorem Rules.forallPart (s : Rules W r) (c : Bool) (h : Mark W τ f)
    (q : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Subst W υ τ π →
      ∀ y, Mark W υ y → Grade W b r υ (fun w => R (π w) (y w))) :
    Grade W b r τ (fun x => ∀ y, Part c y (f x) → R x y) :=
  s.every c h (q _ (Subst.fst _ _) _ (Mark.snd _ _))

omit [Adequate D] in
theorem Slice.congr {P Q : Obj D → Prop} {a : Obj D} (p : Slice W a P)
    (h : ∀ z, mem z a → (P z ↔ Q z)) : Slice W a Q := by
  obtain ⟨b,t,e⟩ := p
  exact ⟨b,t,fun z => (e z).trans (and_congr_right (h z))⟩

theorem Slice.neg {P : Obj D → Prop} {a : Obj D} (p : Slice W a P) (v : W.has a) :
    Slice W a (fun x => ¬P x) := by
  obtain ⟨b,t,e⟩ := p
  exact ⟨minus a b,Scope.minus v t,fun z => (mem_minus _ _ _).trans (by rw [e];tauto)⟩

theorem Rules.base (W : Scope D) : Rules W 0 := by
  constructor
  · intro X τ P Q b p q
    obtain ⟨A,h,t⟩ := Grade.base.mp p
    obtain ⟨B,k,u⟩ := Grade.base.mp q
    exact Grade.base.mpr ⟨_,h.and k,fun _ a => and_congr (t _ a) (u _ a)⟩
  · intro X τ R b c f a p
    obtain ⟨A,h,t⟩ := Grade.base.mp p
    refine Grade.base.mpr ⟨_,Plain.some (R:=fun x y => A (x,y)) c a h,?_⟩
    intro x l
    exact exists_congr fun y => and_congr_right fun m =>
      t _ (l.extra (Scope.lower (a.active l) (part_prior m)))
  intro P b a p h
  obtain ⟨Q,d,e⟩ := Grade.base.mp p
  exact (d.fast.sep h).congr fun _ m => (e _ (.one (Scope.down h m))).symm

#print axioms Rules.base
end GapStudy.ThreeSort.Local.Obj
