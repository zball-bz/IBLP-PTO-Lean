import StrongUpper.Reflection

/-! A complete phase on one transitive old level can be read by
separation in the old head. Partial tables here are merely old
objects, checked up to a specified old ordinal. -/
namespace GapStudy.GapNext.StrongUpper
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open scoped Classical
noncomputable section
variable {B : Scene} {m n : ℕ}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
open Language
open Inner (Unary Relation)
open _root_.GapStudy.GapNext.StrongUpper.Clock (Stage mark slot)
variable {x y z : Y→B.O} {i j : Fin m} {a b c t u v w : B.O} {π : Z→Y}
abbrev EarlierRows (B : Scene) (m : ℕ) := Fin m → B.O

def patch (f : EarlierRows B m) (i : Fin m) (P : B.O→Prop) : Table B m :=
  fun j => if j=i then P else Domain (f j)

def current (c : B.O) (f : EarlierRows B m) (i : Fin m) (p : Expr B m)
    (P : B.O→Prop) (q : Stage B) (x : B.O) :=
  p.read (Domain c) (clip (patch f i P) i (stamp q)) (key q x)

def Part (c : B.O) (f : EarlierRows B m) (i : Fin m) (p : Expr B m)
    (g : B.O) (t : Stage B) :=
  ∀ q, q≤t → ∀ x, Domain c (key q x) →
    (Domain g (key q x) ↔ current c f i p (Domain g) q x)

def Observed (B : Scene) (Γ : Set (Y→B.U)) (P : Y→B.O→Prop) :=
  ∀ ⦃Z : Type⦄ ⦃Δ : Set (Z→B.U)⦄ (π : Z→Y), Map B.H Δ Γ π →
    ∀ z : Z→B.O, Object B Δ z → Def B.H Δ (fun w => P (π w) (z w))

theorem observed_mem (w0 : Object B Γ x) : Observed B Γ (fun y => Domain (x y)) :=
  fun _ _ _ k _ u => member u (w0.comp _ k)

theorem patch_known (f : EarlierRows B m) (i : Fin m)
    {P : Y→B.O→Prop} (h : Observed B Γ P) :
    Known B Γ (fun y => patch f i (P y)) := by
  intro Z Δ π t j x u
  by_cases k : j=i
  · simp only [patch,if_pos k];exact h _ t x u
  simp only [patch,if_neg k]
  exact member u (object_const (f j))

theorem current_def (c : B.O) (f : EarlierRows B m) (i : Fin m) (p : Expr B m)
    {P : Y→B.O→Prop} (h : Observed B Γ P) {q : Y→Stage B}
    (a : Time B Γ q) (e : Object B Γ x) :
    Def B.H Γ (fun y => current c f i p (P y) (q y) (x y)) :=
  p.known (member_in c) (clip_known (patch_known f i h) i (period a)) (key_obj a e)

theorem le_time {q s : Y→Stage B} (a : Time B Γ q) (b : Time B Γ s) :
    Def B.H Γ (fun y => q y ≤ s y) :=
  (Def.mem b a).neg.congr fun y => not_lt (a:=s y) (b:=q y)

theorem Part.test (c : B.O) (f : EarlierRows B m) (i : Fin m) (p : Expr B m)
    {g : Y→B.O} {s : Y→Stage B} (a : Object B Γ g) (b : Time B Γ s) :
    Def B.H Γ (fun y => Part c f i p (g y) (s y)) := by
  refine allStage ?_
  intro Z Δ π h q t
  refine (le_time t (h.term b)).imp (allObj ?_)
  intro J Θ ρ k x e
  have l := a.comp _ (h.trans k)
  have u := key_obj (k.term t) e
  exact (member u (object_const c)).imp ((member u l).iff
    (current_def _ _ _ _ (observed_mem l) (k.term t) e))

theorem Part.below {f : EarlierRows B m} {p : Expr B m} {g : B.O} {q s : Stage B}
    (h : Part c f i p g s) (l : q≤s) : Part c f i p g q :=
  fun b e => h b (e.trans l)

def accumulated (c : B.O) (f : EarlierRows B m) (i : Fin m) (p : Expr B m) (z : B.O) :=
  ∃ t x, key t x=z ∧ ∃ g, Part c f i p g t ∧ Domain g z

theorem accumulated_def (c : B.O) (f : EarlierRows B m) (i : Fin m) (p : Expr B m) :
    Unary B (accumulated c f i p) := by
  intro Y Γ z w
  refine exStage ?_
  intro Z Δ π h t v
  refine exObj ?_
  intro J Θ ρ k x u
  have e := h.trans k
  refine (equal (key_obj (k.term v) u) (w.comp _ e)).and (exObj ?_)
  intro L Λ σ m g b
  exact (Part.test _ _ _ _ b ((k.trans m).term v)).and (member (w.comp _ (e.trans m)) b)

def finalRow (c : B.O) (f : EarlierRows B m) (i : Fin m) (p : Expr B m) (z : B.O) :=
  ∃ t x, key t x=z ∧ current c f i p (accumulated c f i p) t x

theorem finalRow_def (c : B.O) (f : EarlierRows B m) (i : Fin m) (p : Expr B m) :
    Unary B (finalRow c f i p) := by
  intro Y Γ z w
  refine exStage ?_
  intro Z Δ π h t v
  refine exObj ?_
  intro J Θ ρ k x u
  exact (equal (key_obj (k.term v) u) (w.comp _ (h.trans k))).and
    (current_def c f i p (P:=fun _ => accumulated c f i p)
      (fun _ _ _ _ _ b => accumulated_def c f i p _ b) (k.term v) u)

#print axioms finalRow_def
end
end GapStudy.GapNext.StrongUpper
