/- Adapted from the shared YNext/ClockRule.lean. This version takes a
common bare head with all positive cuts, without arithmetic truth. -/
import StrongUpper.ClockKey

/-! The recursion body may inspect arbitrary earlier answers and
arbitrary old objects. Forcing the strict guard here rules out any
dependence on an as-yet unsolved key. -/
namespace GapStudy.GapNext.StrongUpper.Clock
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open _root_.OmegaY.PTO.Gap.Thin.Canonical (Axis)
open scoped Classical
noncomputable section
variable {m : ℕ} {B : Scene}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


abbrev Oracle (B : Scene) (m : ℕ) := Tick B m → B.O → Prop

def Known (B : Scene) (Γ : Set (Y→B.U)) (R : Y→Oracle B m) :=
  ∀ ⦃Z : Type⦄ ⦃Δ : Set (Z→B.U)⦄ (π : Z→Y), Map B.H Δ Γ π →
    ∀ (i : Fin m) (o : Z→Stage B) (x : Z→B.O),
      Term B.H Δ (mark B ∘ o) → Term B.H Δ (slot B ∘ x) →
        Def B.H Δ (fun z => R (π z) (i,o z) (x z))

structure Program (B : Scene) (m : ℕ) where
  body : Tick B m → B.O → Oracle B m → Prop
  small : ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄ (i : Fin m) (o : Y→Stage B) (x : Y→B.O)
    (R : Y→Oracle B m), Term B.H Γ (mark B ∘ o) → Term B.H Γ (slot B ∘ x) →
      Known B Γ R → Def B.H Γ (fun y => body (i,o y) (x y) (R y))

def Guard (R : Oracle B m) (t : Tick B m) : Oracle B m :=
  fun v x => Before v t ∧ R v x

theorem Known.comp {R : Y→Oracle B m} (h : Known B Γ R) {π : Z→Y} (a : Map B.H Δ Γ π) :
    Known B Δ (R ∘ π) :=
  fun _ _ _ g => h _ (a.trans g)

theorem Known.guard {R : Y→Oracle B m} (h : Known B Γ R) (i : Fin m)
    {o : Y→Stage B} (u : Term B.H Γ (mark B ∘ o)) :
    Known B Γ (fun y => Guard (R y) (i,o y)) := by
  intro Z Δ π a j p x k v
  exact (prior (x:=p) (y:=o ∘ π) j i k (a.term u)).and (h π a j p x k v)

namespace Program
variable (F : Program B m)

def step (R : Oracle B m) (t : Tick B m) (x : B.O) := F.body t x (Guard R t)

def Pass (R : Oracle B m) (t : Tick B m) :=
  ∀ a, Within a t → ∀ x, R a x ↔ F.step R a x

theorem agree {R S : Oracle B m} {t : Tick B m} (h : ∀ u, Before u t → ∀ x, R u x ↔ S u x) :
    ∀ x, F.step R t x ↔ F.step S t x := by
  have e : Guard R t=Guard S t := by
    funext u x
    exact propext ⟨fun v => ⟨v.1,(h _ v.1 _).mp v.2⟩,fun v => ⟨v.1,(h _ v.1 _).mpr v.2⟩⟩
  intro x;rw [step,step,e]

theorem step_def {R : Y→Oracle B m} (h : Known B Γ R) (i : Fin m)
    {o : Y→Stage B} {x : Y→B.O} (a : Term B.H Γ (mark B ∘ o)) (b : Term B.H Γ (slot B ∘ x)) :
    Def B.H Γ (fun y => F.step (R y) (i,o y) (x y)) :=
  F.small _ _ _ _ a b (h.guard _ a)

theorem pass_def {R : Y→Oracle B m} (h : Known B Γ R) (i : Fin m)
    {o : Y→Stage B} (a : Term B.H Γ (mark B ∘ o)) :
    Def B.H Γ (fun y => F.Pass (R y) (i,o y)) := by
  have z : Def B.H Γ (fun y => ∀ j t, Within (j,t) (i,o y) →
      ∀ x, R y (j,t) x ↔ F.step (R y) (j,t) x) := by
    refine Def.finite B.H (p:=fun j y => ∀ t, Within (j,t) (i,o y) →
      ∀ x, R y (j,t) x ↔ F.step (R y) (j,t) x) ?_
    intro j
    let e := Map.fst B.H Γ (mark B)
    let g := Map.fst B.H (up Γ (mark B)) (slot B)
    have t := Term.snd B.H Γ (mark B)
    have v := Term.snd B.H (up Γ (mark B)) (slot B)
    refine Def.all (S:=fun p : Y×Stage B => Within (j,p.2) (i,o p.1) →
      ∀ x, R p.1 (j,p.2) x ↔ F.step (R p.1) (j,p.2) x) ?_ (cover B)
    refine (inside (x:=Prod.snd) (y:=o ∘ Prod.fst) j i t (e.term a)).imp ?_
    refine Def.all (S:=fun p : (Y×Stage B)×B.O =>
      R p.1.1 (j,p.1.2) p.2 ↔ F.step (R p.1.1) (j,p.1.2) p.2) ?_ (Local.olds B.H)
    exact (h _ (e.trans g) _ _ _ (g.term t) v).iff
      (F.step_def (h.comp (e.trans g)) _ (o:=Prod.snd ∘ Prod.fst) (x:=Prod.snd) (g.term t) v)
  exact z.congr fun _ => ⟨fun w a => w a.1 a.2,fun w j t => w (j,t)⟩

end Program
#print axioms Program.pass_def
end
end GapStudy.GapNext.StrongUpper.Clock
