import ZThree.Constructible

/-!
Explicit definability of functions by their graphs. There are no
additional primitive function symbols in the object language.
-/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
open Function OneY.PairPTO.ACA
variable {M : Model} {X Y Z : Type} {Γ : Ctx M X} {Δ : Ctx M Y} {π : Y → X}
    {x y z : X → M.R} {i j k : X → M.N} {f : X → M.F}

structure Num (Γ : Ctx M X) (i : X → M.N) : Prop where
  graph : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
    ∀ {j : Y → M.N}, Term Δ.num j → Simple Δ (fun w => i (π w) = j w)

structure Real (Γ : Ctx M X) (x : X → M.R) : Prop where
  graph : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
    ∀ {y : Y → M.R}, Term Δ.real y → Simple Δ (fun w => x (π w) = y w)

theorem Num.comp (a : Num Γ i) (p : Map Δ Γ π) : Num Δ (i ∘ π) :=
  ⟨fun _ q _ v => a.graph _ (p.trans q) v⟩

theorem Real.comp (a : Real Γ x) (p : Map Δ Γ π) : Real Δ (x ∘ π) :=
  ⟨fun _ q _ v => a.graph _ (p.trans q) v⟩

theorem num (h : Term Γ.num i) : Num Γ i :=
  ⟨fun _ m _ v => Simple.eq (m.num h) v⟩

theorem real (h : Term Γ.real x) : Real Γ x :=
  ⟨fun _ m _ v => Simple.eqR (m.real h) v⟩

theorem Num.const (i : M.N) : Num Γ (fun _ => i) := num (Term.const _)
theorem Real.const (x : M.R) : Real Γ (fun _ => x) := real (Term.const _)

theorem Num.use {P : X → M.N → Prop} (a : Num Γ i)
    (d : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ {j : Y → M.N}, Term Δ.num j → Simple Δ (fun w => P (π w) (j w))) :
    Simple Γ (fun w => P w (i w)) := by
  refine (exN (R:=fun w z => i w=z ∧ P w z) (fun _ m _ t =>
    (a.graph _ m t).and (d _ m t))).congr fun _ => ?_
  simp

theorem Real.use {P : X → M.R → Prop} (a : Real Γ x)
    (d : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ {y : Y → M.R}, Term Δ.real y → Simple Δ (fun w => P (π w) (y w))) :
    Simple Γ (fun w => P w (x w)) := by
  refine (exR (R:=fun w z => x w=z ∧ P w z) (fun _ m _ t =>
    (a.graph _ m t).and (d _ m t))).congr fun _ => ?_
  simp

theorem Num.eq (a : Num Γ i) (b : Num Γ j) : Simple Γ (fun w => i w = j w) :=
  b.use (P:=fun w v => i w = v) fun π m _ u => a.graph π m u

theorem Num.rel (a : Num Γ i) (b : Num Γ j) (t : ℕ) :
    Simple Γ (fun w => M.pred t (i w) (j w)) :=
  a.use (P:=fun w v => M.pred t v (j w)) fun _ m j h =>
    (b.comp m).use (P:=fun w v => M.pred t (j w) v) fun _ k _ u => Simple.rel t (k.num h) u

theorem Num.lt (a : Num Γ i) (b : Num Γ j) :
    Simple Γ (fun w => M.pred lessIndex (i w) (j w)) := a.rel b _

theorem Real.eq (a : Real Γ x) (b : Real Γ y) : Simple Γ (fun w => x w = y w) :=
  b.use (P:=fun w v => x w=v) fun π m _ u => a.graph π m u

theorem Num.mem (a : Num Γ i) (b : Real Γ x) : Simple Γ (fun w => M.lower (i w) (x w)) :=
  a.use (P:=fun w v => M.lower v (x w)) fun _ m n h =>
    (b.comp m).use (P:=fun w v => M.lower (n w) v) fun _ k _ u => Simple.mem (k.num h) u

theorem Real.elem (a : Real Γ x) (b : Term Γ.fam f) : Simple Γ (fun w => M.upper (x w) (f w)) :=
  a.use (P:=fun w v => M.upper v (f w)) fun _ k _ t => Simple.elem t (k.fam b)

theorem Real.unary {P : M.R → Prop} (a : Real Γ x) (d : Unary (M:=M) P) :
    Simple Γ (fun w => P (x w)) := a.use (P:=fun _ v => P v) fun _ _ _ t => d t

theorem Real.binary {R : M.R → M.R → Prop} (a : Real Γ x) (b : Real Γ y)
    (d : Binary (M:=M) R) : Simple Γ (fun w => R (x w) (y w)) :=
  a.use (P:=fun w v => R v (y w)) fun _ m t h =>
    (b.comp m).use (P:=fun w v => R (t w) v) fun _ k _ u => d (k.real h) u

variable (B : Ground M)

theorem Num.next (a : Num Γ i) : Num Γ (fun w => B.succ (i w)) := by
  constructor
  intro Y Δ π l k t
  exact (a.comp l).use (P:=fun w v => B.succ v = k w) fun _ m _ h => B.succ_def h (m.num t)

theorem Num.pair (a : Num Γ i) (b : Num Γ j) : Num Γ (fun w => B.pack (i w) (j w)) := by
  constructor
  intro Y Δ π l k t
  refine (a.comp l).use (P:=fun w v => B.pack v (j (π w)) = k w) ?_
  intro Z Θ ρ m v h
  refine (b.comp (l.trans m)).use (P:=fun w u => B.pack (v w) u = k (ρ w)) ?_
  intro _ _ _ n _ r
  exact B.pack_def (n.num h) r ((m.trans n).num t)

theorem Real.pair (a : Real Γ x) (b : Real Γ y) :
    Real Γ (fun w => B.pair (x w) (y w)) := by
  constructor
  intro Y Δ π l k t
  refine (a.comp l).use (P:=fun w v => B.pair v (y (π w)) = k w) ?_
  intro Z Θ ρ m v h
  refine (b.comp (l.trans m)).use (P:=fun w u => B.pair (v w) u = k (ρ w)) ?_
  intro _ _ _ n _ r
  exact B.pair_def (n.real h) r ((m.trans n).real t)

theorem Num.numeral (a : Num Γ i) : Real Γ (fun w => B.numeral (i w)) := by
  constructor
  intro Y Δ π l k t
  exact (a.comp l).use (P:=fun w v => B.numeral v = k w) fun _ m _ h => B.numeral_def h (m.real t)

theorem Real.edge (a : Real Γ x) (b : Real Γ y) (c : Term Γ.fam f) :
    Simple Γ (fun w => B.edge (f w) (x w) (y w)) := (a.pair B b).elem c

end GapStudy.ThreeSort.Local
