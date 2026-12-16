import ZThree.WellOrder

/-!
Object-valued equations over a given set. The step may be
existential at level one. Uniqueness is required only for the output,
and only the entries at immediate predecessors may affect the test.
A partial solution need not have a distinguished root.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a g h x y z : Obj D} {R : Obj D → Obj D → Prop}
    {Q : Obj D → Obj D → Obj D → Prop}

abbrev At (g x y : Obj D) := mem (pair x y) g
def HasRow (g x : Obj D) := ∃ y, before y g ∧ At g x y

theorem At.bounds (p : At g x y) : before x g ∧ before y g :=
  ⟨trans (before_pair _ _).1 (earlier p),trans (before_pair _ _).2 (earlier p)⟩

theorem At.row (p : At g x y) : HasRow g x := ⟨y,p.bounds.2,p⟩
theorem At.left (h : W.has g) (p : At g x y) : W.has x := Scope.lower h p.bounds.1
theorem At.right (h : W.has g) (p : At g x y) : W.has y := Scope.lower h p.bounds.2

def Sufficient (a : Obj D) (R : Obj D → Obj D → Prop) (g x : Obj D) :=
  ∀ z, mem z a → R z x → HasRow g z

def Align (a : Obj D) (R : Obj D → Obj D → Prop) (x g h : Obj D) :=
  ∀ z, mem z a → R z x → ∀ y, At g z y ↔ At h z y

def Solution (a : Obj D) (R : Obj D → Obj D → Prop)
    (Q : Obj D → Obj D → Obj D → Prop) (g : Obj D) :=
  ∀ x, before x g → ∀ y, before y g → At g x y →
    mem x a ∧ Sufficient a R g x ∧ Q g x y

theorem Solution.read (h : Solution a R Q g) (p : At g x y) :
    mem x a ∧ Sufficient a R g x ∧ Q g x y := h _ p.bounds.1 _ p.bounds.2 p

structure Equations (W : Scope D) (a : Obj D) (R : Obj D → Obj D → Prop)
    (Q : Obj D → Obj D → Obj D → Prop) : Prop where
  dom : W.has a
  low : LocalRelation W R
  wf : Well W a R
  step : ∀ ⦃X : Type⦄ ⦃τ : Input D X⦄ ⦃g x y⦄, Mark W τ g → Mark W τ x → Mark W τ y →
    Grade W false 1 τ (fun w => Q (g w) (x w) (y w))
  localAt : ∀ ⦃g h x y⦄, W.has g → W.has h → mem x a → W.has y →
    Align a R x g h → (Q g x y ↔ Q h x y)
  single : ∀ ⦃g x y z⦄, W.has g → mem x a → W.has y → W.has z → Q g x y → Q g x z → y=z
  extend : ∀ ⦃g x⦄, W.has g → Solution a R Q g → mem x a → Sufficient a R g x →
    ∃ y, W.has y ∧ Q g x y

variable {X : Type} {τ : Input D X} {i j : X → Obj D}

theorem row_plain (p : Mark W τ i) (q : Mark W τ j) :
    Plain W τ (fun w => HasRow (i w) (j w)) := by
  refine Plain.existsPart true p ?_
  intro Y υ π m y t
  exact Plain.entry (m.pull p) (m.pull q) t

theorem Equations.sufficient (e : Equations W a R Q) (p : Mark W τ i) (q : Mark W τ j) :
    Plain W τ (fun w => Sufficient a R (i w) (j w)) := by
  refine Plain.forallPart false (Mark.const e.dom) ?_
  intro Y υ π m y t
  exact (e.low t (m.pull q)).imp (row_plain (m.pull p) t)

theorem Equations.check (e : Equations W a R Q) (s : Rules W 1) (p : Mark W τ i) :
    Grade W false 1 τ (fun w => Solution a R Q (i w)) := by
  refine s.forallPart true p ?_
  intro Y υ π m x t
  refine s.forallPart true (m.pull p) ?_
  intro Z κ ρ n y k
  let g := (m.trans n).pull p
  have x' := n.pull t
  have l := (Plain.entry g x' k).neg
  have w := (Plain.mem x' (Mark.const e.dom)).and (e.sufficient g x')
  refine (s.either (l.grade _ _) (s.both (w.grade _ _) (e.step g x' k))).congr ?_
  intro z _
  change (¬At _ _ _ ∨ (_ ∧ _) ∧ _) ↔ (At _ _ _ → _ ∧ _ ∧ _)
  tauto

#print axioms Equations.check
end GapStudy.ThreeSort.Local.Obj
