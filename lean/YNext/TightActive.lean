import YNext.TightSchedule

/-! Solve the active phases, then append finitely many externally
specified marker positions. Local definiteness retains the same
single parameter throughout. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

open Hull (Core Low Rich)
variable {δ : Hull.Gate B}

open YNext.Inside.Inner (Unary Relation)
variable {p₀ q₀ r₀ : B.O}

open Clock (Tick Before Oracle Known Program Guard Calc)
variable {p q : Tick B (m-1)}


structure Wired (R : Table B (m+1)) : Prop where
  known : ∃ z : B.U, ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄, Term B.H Γ (fun _=>z) →
    Knows B Γ (fun _ => R)

def SolvedAt (T : Case.Table B) (R : Table B (m+1)) (U : Moment B (m+1)) :=
  ∀ s, R U s ↔ respond (game T m) R U s

theorem active_pass (T : Case.Table B) (m : ℕ) (h : m-1<n) :
    ∃ R : Table B (m+1), Wired R ∧ ∀ U, Occurs U → SolvedAt T R U := by
  let G := activeGame T m
  obtain ⟨u,e⟩ := G.obtain_pool h
  let P := G.pool u
  refine ⟨shared T P,⟨u,fun _ _ h => shared_known T (G.pool_def h)⟩,?_⟩
  intro U a s
  rcases a with a|⟨p,r⟩
  · have b := old_precise (game T m) (fun _ _ p => ⟨p.2.1,p.1⟩) U a
    rw [shared_old a,b.read,respond,respond,shared_early a]
  refine r.access.trans ((G.correct (e p) s).trans ?_)
  change (∃ V, TickFor V p ∧ respond (game T m) (shared T (Guard P p)) V s) ↔ _
  constructor
  · rintro ⟨V,v,t⟩
    obtain rfl := v.inj r
    rwa [respond,shared_guard T P v] at t
  intro z
  exact ⟨U,r,by rw [respond,shared_guard T P r];exact z⟩

def nextAt (T : Case.Table B) (R : Table B (m+1)) (U : Moment B (m+1)) :
    Table B (m+1) :=
  fun V s => (V=U ∧ respond (game T m) R V s) ∨ (V≠U ∧ R V s)

theorem Wired.next (h : Wired R) (T : Case.Table B) (U : Moment B (m+1)) :
    Wired (nextAt T R U) := by
  obtain ⟨v,k⟩ := h.known
  refine ⟨v,?_⟩
  intro Y Γ f J Θ π t V s p q
  have r := k (t.term f)
  exact ((same p (Seen.fixed U)).and (view_respond (game T m) r p (object q))).or
    ((neTime p (Seen.fixed U)).and (reading r p (object q)))

theorem nextAt.lower (T : Case.Table B) (R : Table B (m+1)) (l : V<U) (s : B.O) :
    nextAt T R U V s ↔ R V s := by simp [nextAt,l.ne]

theorem nextAt.previous (T : Case.Table B) (R : Table B (m+1)) (l : V≤U) :
    Until V (nextAt T R U)=Until V R :=
  until_eq fun _ w _ => lower T R (w.trans_le l) _

theorem nextAt.written (T : Case.Table B) (R : Table B (m+1)) (U : Moment B (m+1)) :
    SolvedAt T (nextAt T R U) U := by
  intro s
  rw [respond,nextAt.previous T R le_rfl]
  simp [nextAt,respond]

theorem SolvedAt.kept (h : SolvedAt T R V) (l : V<U) : SolvedAt T (nextAt T R U) V := by
  intro s
  rw [nextAt.lower T R l,h s,respond,respond,nextAt.previous T R l.le]

#print axioms active_pass
#print axioms nextAt.written
end
end YNext.Inside.Language
