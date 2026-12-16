import YNext.GameExpose

/-! Internal invariant rule. The step hypothesis is needed only
at configurations satisfying the invariant, and can use a genuine
reply constructed there. -/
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
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {s d f g h l : B.O} {i j k r p q : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}


variable {X : B.O→Prop}

theorem Fault.impossible (a : Fault T R s h) (d : Internal X) (p : X s)
    (good : X (state h 0) → Good T (state h 0))
    (step : ∀ i, i≤depth h → X (state h i) → SoundAt R h i →
      ∃ z, Use m (state h i) (dial h i) (ask h i) z ∧ X z) : False := by
  have f : Numeric (fun i => X (state h i)) :=
    d.use (view_state (object_const h) (selfN B))
  have x : X (state h 0) := by
    apply backtrack (i:=depth h) f (a.1.symm ▸ p) _ _ (zero_bound B.A _)
    intro j v q
    obtain ⟨c,e⟩ := a.2.1 _ v
    obtain ⟨_,t,b⟩ := step _ (succ_le.mpr v) q c
    exact t.unique e ▸ b
  obtain ⟨c,g⟩ := a.2.2.resolve_left (fun l => l (good x))
  obtain ⟨_,e,_⟩ := step _ (zero_bound B.A _) x c
  exact g ⟨_,e⟩

theorem clear_of (d : Internal X) (p : X s) (legal : Lawful m s)
    (good : ∀ s, X s → Good T s)
    (step : ∀ s, X s → ∀ k g, Call R s k g → ∃ z, Use m s k g z ∧ X z) :
    Clear T R s := by
  refine ⟨legal,?_⟩
  rintro ⟨h,a⟩
  exact a.impossible d p (good _) (fun _ _ q => step _ q _ _)

theorem Game.prove (a : Game T R) (d : Internal X) (p : X s) (legal : Fits U s)
    (good : ∀ s, X s → Good T s)
    (step : ∀ s, X s → ∀ k g, Call R s k g → ∃ z, Use m s k g z ∧ X z) : R U s :=
  (a.read U s).mpr ⟨legal.2,clear_of d p legal.1 good step⟩

theorem clear_reflect {M : B.O→B.O→Prop}
    (d : Internal (fun s => ∃ f, M s f ∧ Clear T R f))
    (p : M s f) (a : Clear T R f) (l : Lawful m s)
    (equal : ∀ s f, M s f → raw B.A (sheet s)=raw B.A (sheet f))
    (sim : ∀ s f, M s f → Clear T R f → ∀ k g, Call R s k g →
      ∃ z d, Use m s k g z ∧ M z d ∧ Clear T R d) : Clear T R s := by
  refine clear_of d ⟨_,p,a⟩ l ?_ ?_
  · rintro s ⟨f,u,v⟩
    rw [Good,equal _ _ u];exact v.good
  rintro s ⟨f,u,v⟩ k g c
  obtain ⟨z,d,w,p,q⟩ := sim _ _ u v k g c
  exact ⟨z,w,d,p,q⟩

#print axioms Fault.impossible
#print axioms Game.prove
#print axioms clear_reflect
end
end YNext.Inside.Language
