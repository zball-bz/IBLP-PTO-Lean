import ZThree.Plain

/-!
Semantic normal forms with an exact number of alternating unbounded
blocks over a selected scope. At positive depth each block needs
only one object, as finite tuples can be encoded by pairs. At depth
zero both polarities amount to bounded tests.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {π : Y → X} {P Q : X → Prop} {r : ℕ} {b : Bool}

def Grade (W : Scope D) : Bool → ℕ → {X : Type} → Input D X → (X → Prop) → Prop
  | _, 0, _, τ, P => ∃ Q, Plain W τ Q ∧ ∀ x, Active W τ x → (P x ↔ Q x)
  | false, r+1, _, τ, P => ∃ Q, Grade W true r (extra τ) Q ∧
      ∀ x, Active W τ x → (P x ↔ ∃ y, W.has y ∧ Q (x,y))
  | true, r+1, _, τ, P => ∃ Q, Grade W false r (extra τ) Q ∧
      ∀ x, Active W τ x → (P x ↔ ∀ y, W.has y → Q (x,y))

theorem Grade.base : Grade W b 0 τ P ↔
    ∃ Q, Plain W τ Q ∧ ∀ x, Active W τ x → (P x ↔ Q x) := by
  cases b <;> rw [Grade]

theorem Grade.sig : Grade W false (r+1) τ P ↔
    ∃ Q, Grade W true r (extra τ) Q ∧
      ∀ x, Active W τ x → (P x ↔ ∃ y, W.has y ∧ Q (x,y)) := by rw [Grade]

theorem Grade.pi : Grade W true (r+1) τ P ↔
    ∃ Q, Grade W false r (extra τ) Q ∧
      ∀ x, Active W τ x → (P x ↔ ∀ y, W.has y → Q (x,y)) := by rw [Grade]

theorem Grade.congr (p : Grade W b r τ P) (e : ∀ x, Active W τ x → (P x ↔ Q x)) :
    Grade W b r τ Q := by
  cases r with
  | zero =>
    obtain ⟨R,k,t⟩ := base.mp p
    exact base.mpr ⟨R,k,fun x a => (e x a).symm.trans (t x a)⟩
  | succ r =>
    cases b with
    | false =>
      obtain ⟨R,k,t⟩ := sig.mp p
      exact sig.mpr ⟨R,k,fun x a => (e x a).symm.trans (t x a)⟩
    | true =>
      obtain ⟨R,k,t⟩ := pi.mp p
      exact pi.mpr ⟨R,k,fun x a => (e x a).symm.trans (t x a)⟩

theorem Grade.comp (p : Grade W b r τ P) (m : Subst W υ τ π) : Grade W b r υ (P ∘ π) := by
  induction r generalizing b X Y with
  | zero =>
    obtain ⟨R,k,t⟩ := base.mp p
    exact base.mpr ⟨_,k.comp m,fun _ a => t _ (m.active a)⟩
  | succ r ih =>
    cases b with
    | false =>
      obtain ⟨R,k,t⟩ := sig.mp p
      exact sig.mpr ⟨_,ih k m.up,fun _ a => t _ (m.active a)⟩
    | true =>
      obtain ⟨R,k,t⟩ := pi.mp p
      exact pi.mpr ⟨_,ih k m.up,fun _ a => t _ (m.active a)⟩

theorem Grade.neg (p : Grade W b r τ P) : Grade W (!b) r τ (fun x => ¬P x) := by
  induction r generalizing b X with
  | zero =>
    obtain ⟨R,k,t⟩ := base.mp p
    exact base.mpr ⟨_,k.neg,fun x a => not_congr (t x a)⟩
  | succ r ih =>
    cases b with
    | false =>
      obtain ⟨R,k,t⟩ := sig.mp p
      refine pi.mpr ⟨_,ih k,?_⟩
      intro x a
      simp [t x a]
    | true =>
      obtain ⟨R,k,t⟩ := pi.mp p
      refine sig.mpr ⟨_,ih k,?_⟩
      intro x a
      simp [t x a]

theorem Grade.flip (p : Grade W (!b) r τ (fun x => ¬P x)) : Grade W b r τ P := by
  have q := p.neg
  rw [Bool.not_not] at q
  exact q.congr fun _ _ => not_not

theorem Grade.turn (p : Grade W b r τ P) : Grade W (!b) (r+1) τ P := by
  obtain ⟨z,h⟩ := Scope.exists_object W
  cases b with
  | false =>
    refine pi.mpr ⟨_,p.comp (.fst W τ),?_⟩
    exact fun x _ => ⟨fun k _ _ => k,fun k => k z h⟩
  | true =>
    refine sig.mpr ⟨_,p.comp (.fst W τ),?_⟩
    exact fun x _ => ⟨fun k => ⟨z,h,k⟩,fun ⟨_,_,k⟩ => k⟩

theorem Plain.grade (p : Plain W τ P) (b : Bool) (r : ℕ) : Grade W b r τ P := by
  induction r generalizing b with
  | zero => exact Grade.base.mpr ⟨_,p,fun _ _ => Iff.rfl⟩
  | succ r ih =>
    have t := (ih (!b)).turn
    rw [Bool.not_not] at t
    exact t

theorem Grade.raise (p : Grade W b r τ P) : Grade W b (r+1) τ P := by
  induction r generalizing b X with
  | zero =>
    obtain ⟨_,h,t⟩ := base.mp p
    exact (h.grade b 1).congr fun x a => (t x a).symm
  | succ r ih =>
    cases b with
    | false =>
      obtain ⟨R,k,t⟩ := sig.mp p
      exact sig.mpr ⟨R,ih k,t⟩
    | true =>
      obtain ⟨R,k,t⟩ := pi.mp p
      exact pi.mpr ⟨R,ih k,t⟩

theorem Grade.shift (p : Grade W b r τ P) (c : Bool) : Grade W c (r+1) τ P := by
  cases b <;> cases c
  · exact p.raise
  · exact p.turn
  · exact p.turn
  exact p.raise

#print axioms Grade.comp
#print axioms Grade.neg
#print axioms Grade.shift
end GapStudy.ThreeSort.Local.Obj
