import YNext.ReadMoment

/-! Four-coordinate recursion over the exact clock used in the 02
argument. The middle coordinates allow arbitrary old ordinals, and
the highest owner and digit are available as genuine extra labels. -/
namespace YNext.Inside.Clock
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open _root_.OmegaY.PTO.Gap.Thin.Canonical (Axis)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}

open Bare.Endpoint.Local (Point Eval)
variable {a b : Y→Moment B m}


abbrev Table (B : Case n) (m : ℕ) := Moment B m → B.O → Prop
def Until (a : Moment B m) (R : Table B m) : Table B m := fun b x => b.Lt a ∧ R b x

def Knows (B : Case n) (Γ : Set (Y→B.U)) (R : Y→Table B m) :=
  ∀ ⦃Z : Type⦄ ⦃Δ : Set (Z→B.U)⦄ (π : Z→Y), Map B.H Δ Γ π →
    ∀ (a : Z→Moment B m) (x : Z→B.O), Seen B Δ a → Term B.H Δ (slot B ∘ x) →
      Def B.H Δ (fun z => R (π z) (a z) (x z))

def pull (R : Oracle B (Moment.count m)) : Table B m := fun a => R a.time

theorem Known.knows {R : Y→Oracle B (Moment.count m)} (q : Known B Γ R) :
    Knows B Γ (pull ∘ R) := by
  intro Z Δ π u t x h l
  refine h.at_time (P:=fun z v => R (π z) v (x z)) ?_
  intro J Θ ρ v i y a
  let w := Map.fst B.H Θ (mark B)
  refine Calc.use a (P:=fun s => R (π (ρ s.1)) (i,s.2) (x (ρ s.1))) ?_
  exact q _ ((u.trans v).trans w) i Prod.snd _ (Term.snd B.H _ _) (w.term (v.term l))

structure Script (B : Case n) (m : ℕ) where
  body : Moment B m→B.O→Table B m→Prop
  small : ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄ (a : Y→Moment B m) (x : Y→B.O) (R : Y→Table B m),
    Seen B Γ a → Term B.H Γ (slot B ∘ x) → Knows B Γ R →
      Def B.H Γ (fun y => body (a y) (x y) (R y))

namespace Script
variable (F : Script B m)

def compile : Program B (Moment.count m) where
  body p x R := ∃ a, a.time=p ∧ F.body a x (pull R)
  small := by
    intro Y Γ i o x R p u v
    refine exMoment ?_
    intro Z Δ π h a t
    exact (t.matches i (o:=o ∘ π) (h.term p)).and
      (F.small a (x ∘ π) _ t (h.term u) (v.comp h).knows)

theorem pair (R : Oracle B (Moment.count m)) (a : Moment B m) :
    pull (Guard R a.time)=Until a (pull R) := by
  funext b x
  exact propext (and_congr ⟨Moment.reflect,Moment.strict⟩ Iff.rfl)

theorem correct {R : Oracle B (Moment.count m)}
    (w : ∀ s x, R s x ↔ F.compile.step R s x) (a : Moment B m) (x : B.O) :
    pull R a x ↔ F.body a x (Until a (pull R)) := by
  rw [←pair]
  apply (w a.time x).trans
  constructor
  · rintro ⟨y,e,p⟩
    exact (Moment.injective e) ▸ p
  exact fun p => ⟨a,rfl,p⟩

/-- A single pool parameter gives a bounded definition of all the
answers, including at the top symbol. -/
theorem solve (count : 2*m+1<n) :
    ∃ (R : Table B m) (z : B.U),
      (∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄, Term B.H Γ (fun _=>z) →
        Knows B Γ (fun _ => R)) ∧
      ∀ a x, R a x ↔ F.body a x (Until a R) := by
  obtain ⟨z,t⟩ := F.compile.obtain_pool count
  refine ⟨pull (F.compile.pool z),z,?_,F.correct (fun a => F.compile.correct (t a))⟩
  intro Y Γ h
  exact (F.compile.pool_def h).knows
end Script

#print axioms Script.solve
end
end YNext.Inside.Clock
