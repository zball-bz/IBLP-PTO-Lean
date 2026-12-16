import StrongUpper.Key

/-! Translate a finite list of expressions to the ordinal clock.
A completed answer is available as an ambient bounded predicate
with fixed parameters, without a class comprehension axiom. -/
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

def Rich (B : Scene) (Γ : Set (Y→B.U)) := ∀ a : B.U, Term B.H Γ (fun _ => a)

theorem Rich.comp (h : Rich B Γ) (k : Map B.H Δ Γ π) : Rich B Δ :=
  fun _ => k.term (h _)

def enlarged (Γ : Set (Y→B.U)) := {x : Y→B.U | BoundedDef.Term Γ x}

theorem external {P : Y→Prop} (h : Def B.H (enlarged Γ) P) : BoundedDef.Def B.V Γ P :=
  h.forget.comp id (fun _ t => t)

theorem rich (Γ : Set (Y→B.U)) : Rich B (enlarged Γ) :=
  fun x => .inl (BoundedDef.Term.const x)

def External (R : Table B m) :=
  ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄, Rich B Γ → Known B Γ (fun _ => R)

abbrev Script (B : Scene) (m : ℕ) := Fin m → Expr B m

structure Runs (F : Script B m) (R : Table B m) : Prop where
  outer : External R
  valid : ∀ i z, R i z → ∃ t x, key t x=z
  read : ∀ i t x, R i (key t x) ↔ (F i).eval (clip R i (stamp t)) (key t x)

def machine (F : Script B m) : Clock.Program B m where
  body t x R := (F t.1).eval (flatten R) (key t.2 x)
  small := by
    intro Y Γ i o x R t u h
    exact (F i).known (plain_true B) (flatten_known h) (key_obj t (object u))

theorem runs (F : Script B m) : ∃ R, Runs F R := by
  obtain ⟨u,w⟩ := (machine F).obtain_pool
  let R := (machine F).pool u
  refine ⟨flatten R,?_,?_,?_⟩
  · intro Y Γ r
    exact flatten_known ((machine F).pool_def (r u))
  · rintro i z ⟨t,x,e,_⟩;exact ⟨_,_,e⟩
  intro i t x
  rw [flatten_key]
  have h := (machine F).correct (w (i,t)) x
  change R (i,t) x ↔ (F i).eval (flatten (Clock.Guard R (i,t))) (key t x) at h
  rw [guarded] at h
  exact h

theorem agree_clip {R S : Table B m} {t : Stage B}
    (e : ∀ q : Clock.Tick B m, Clock.Before q (i,t) → ∀ x,
      R q.1 (key q.2 x) ↔ S q.1 (key q.2 x))
    (v0 : ∀ j z, R j z → ∃ q x, key q x=z)
    (w0 : ∀ j z, S j z → ∃ q x, key q x=z) :
    clip R i (stamp t)=clip S i (stamp t) := by
  funext j z
  apply propext
  by_cases l : ∃ q x, key q x=z
  · obtain ⟨q,x,rfl⟩ := l
    rw [clip_key,clip_key]
    exact and_congr_right fun h => e (j,q) h x
  exact iff_of_false (fun u => l (v0 _ _ u.2)) (fun u => l (w0 _ _ u.2))

theorem Runs.unique {F : Script B m} {R S : Table B m} (h : Runs F R) (k : Runs F S) : R=S := by
  let P := fun t : Clock.Tick B m => ∀ x, R t.1 (key t.2 x) ↔ S t.1 (key t.2 x)
  have d (i : Fin m) : BoundedDef.Def B.V {mark B} (fun t => P (i,t)) := by
    let Γ := enlarged ({mark B} : Set (Stage B→B.U))
    have t : Time B Γ id := .inl (Or.inl rfl)
    refine external (allObj ?_)
    intro Y Δ π a x q
    have u := code_box ((period t).comp _ a) q
    exact (h.outer (rich _) _ a i _ u).iff (k.outer (rich _) _ a i _ u)
  have a : ∀ t, P t := by
    apply Clock.induct P d
    rintro ⟨i,t⟩ ih x
    exact (h.read i t x).trans (by rw [agree_clip ih h.valid k.valid,k.read])
  funext i z
  apply propext
  by_cases l : ∃ q x, key q x=z
  · obtain ⟨q,x,rfl⟩ := l;exact a (i,q) x
  exact iff_of_false (fun u => l (h.valid _ _ u)) (fun u => l (k.valid _ _ u))

#print axioms runs
#print axioms Runs.unique
end
end GapStudy.GapNext.StrongUpper
