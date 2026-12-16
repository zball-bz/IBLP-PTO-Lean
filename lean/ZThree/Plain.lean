import ZThree.Variables

/-! A bounded predicate with parameters from W can be tested and
separated in any larger limit universe, with arbitrary simultaneous
substitution of variables and parameters. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W U V : Scope D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {π : Y → X} {f g h : X → Obj D} {P Q : X → Prop}
    {R : X → Obj D → Prop} {c : Bool}

def Plain (W : Scope D) (τ : Input D X) (P : X → Prop) :=
  ∀ ⦃V : Scope D⦄, Within W V →
    ∀ {Y : Type} {υ : Input D Y} {π : Y → X}, Subst V υ τ π → Fast V υ (P ∘ π)

theorem Plain.fast (p : Plain W τ P) : Fast W τ P := p (.refl W) (.refl _ _)

theorem Plain.widen (p : Plain W τ P) (e : Within W U) : Plain U τ P :=
  fun {_} w {_ _ _} m => p (e.trans w) m

theorem Plain.comp (p : Plain W τ P) (m : Subst W υ τ π) : Plain W υ (P ∘ π) :=
  fun {_} e {_ _ _} n => p e ((m.widen e).trans n)

theorem Plain.congr (p : Plain W τ P) (h : ∀ x, P x ↔ Q x) : Plain W τ Q :=
  (show P=Q from funext fun _ => propext (h _)) ▸ p

theorem Plain.neg (p : Plain W τ P) : Plain W τ (fun x => ¬P x) :=
  fun {_} e {_ _ _} m => (p e m).neg
theorem Plain.and (p : Plain W τ P) (q : Plain W τ Q) : Plain W τ (fun x => P x ∧ Q x) :=
  fun {_} e {_ _ _} m => (p e m).and (q e m)
theorem Plain.or (p : Plain W τ P) (q : Plain W τ Q) : Plain W τ (fun x => P x ∨ Q x) :=
  fun {_} e {_ _ _} m => (p e m).or (q e m)
theorem Plain.imp (p : Plain W τ P) (q : Plain W τ Q) : Plain W τ (fun x => P x → Q x) :=
  fun {_} e {_ _ _} m => (p e m).imp (q e m)

theorem Plain.eq (a : Mark W τ f) (b : Mark W τ g) :
    Plain W τ (fun x => f x=g x) :=
  fun {_} e {_ _ _} m => (m.pull (a.widen e)).eq (m.pull (b.widen e))

theorem Plain.mem (a : Mark W τ f) (b : Mark W τ g) :
    Plain W τ (fun x => Obj.mem (f x) (g x)) :=
  fun {_} e {_ _ _} m => (m.pull (a.widen e)).mem (m.pull (b.widen e))
theorem Plain.before (a : Mark W τ f) (b : Mark W τ g) :
    Plain W τ (fun x => Obj.before (f x) (g x)) :=
  fun {_} e {_ _ _} m => (m.pull (a.widen e)).before (m.pull (b.widen e))
theorem Plain.pair (a : Mark W τ f) (b : Mark W τ g) (d : Mark W τ h) :
    Plain W τ (fun x => f x=Obj.pair (g x) (h x)) :=
  fun {_} e {_ _ _} m => (m.pull (a.widen e)).pair (m.pull (b.widen e)) (m.pull (d.widen e))

def Part (c : Bool) (x y : Obj D) := if c then before x y else mem x y

omit [Adequate D] in
theorem part_prior {x y : Obj D} (p : Part c x y) : before x y := by
  cases c
  · exact earlier p
  exact p

theorem Plain.part (c : Bool) (a : Mark W τ f) (b : Mark W τ g) :
    Plain W τ (fun x => Part c (f x) (g x)) := by
  cases c
  · exact Plain.mem a b
  exact Plain.before a b

theorem Plain.some (c : Bool) (a : Mark W τ f)
    (p : Plain W (extra τ) (fun w => R w.1 w.2)) :
    Plain W τ (fun x => ∃ y, Part c y (f x) ∧ R x y) := by
  intro V e Y υ π m
  have t := m.pull (a.widen e)
  exact fastRegion t (fun _ _ h => part_prior h.1)
    (((Plain.part c (Mark.snd _ τ) a.fst).and p) e m.up)

theorem Plain.each (c : Bool) (a : Mark W τ f)
    (p : Plain W (extra τ) (fun w => R w.1 w.2)) :
    Plain W τ (fun x => ∀ y, Part c y (f x) → R x y) :=
  (Plain.some (R:=fun x y => ¬R x y) c a p.neg).neg.congr fun _ => by simp

theorem Scope.part_set {c : Bool} {x : Obj D} (p : W.has x) :
    ∃ a, W.has a ∧ ∀ z, mem z a ↔ Part c z x := by
  cases c
  · exact ⟨x,p,fun _ => Iff.rfl⟩
  obtain ⟨S,l,h⟩ := Scope.lower_stage p
  obtain ⟨v,k,e⟩ := ((Mark.id W).before (Mark.const p)).sep l
  exact ⟨v,k,fun z => (e z).trans (and_iff_right_of_imp fun t =>
    (mem_level _ _).mpr (h.before t))⟩

#print axioms Plain.some
#print axioms Scope.part_set
end GapStudy.ThreeSort.Local.Obj
