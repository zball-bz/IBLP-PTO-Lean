import YNext.TightGuard

/-! Reading and moving a game at a fixed deadline.
Unrestricted changes of a position will be distinguished from
questions, whose supplier must satisfy the deadline. -/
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

variable {H : Moment B (m+1)}


theorem CapGame.expose (a : CapGame T R H) (Γ : Set (Y→B.U)) :
    Knows B (params Γ) (fun _ => R) := by
  obtain ⟨v,q⟩ := a.known
  exact q (.inl (.inr ⟨v,rfl⟩))


theorem CapGame.internal (a : CapGame T R H) {X : B.O→Prop} 
    (d : ∀ {Y : Type} {Γ : Set (Y→B.U)} (u : Y→B.O), Object B Γ u →
      Knows B Γ (fun _ => R) → Def B.H Γ (fun z => X (u z))) :
    Internal X :=
  exposed (d id (object (available (.inl rfl))) (a.expose _))

theorem CapGame.numeric (a : CapGame T R H) {X : B.N→Prop}
    (d : ∀ {Y : Type} {Γ : Set (Y→B.U)} (u : Y→B.N), Number B Γ u →
      Knows B Γ (fun _ => R) → Def B.H Γ (fun z => X (u z))) :
    Numeric X :=
  exposed (d id (Eval.number _ (available (.inl rfl))) (a.expose _))


theorem CapGame.earlier (z : CapGame T R H) {P : Moment B (m+1)→Prop}
    (d : ∀ {Y : Type} {Γ : Set (Y→B.U)} (t : Y→Moment B (m+1)), Seen B Γ t →
      Knows B Γ (fun _ => R) → Def B.H Γ (fun y => P (t y)))
    (step : ∀ U, (∀ V, V<U → P V) → P U) : ∀ U, P U := by
  let Q := fun j : Clock.Tick B (Moment.count (m+1)) => ∀ U, Moment.time U=j → P U
  have f : ∀ i, BoundedDef.Def B.V {Clock.mark B} (fun y => Q (i,y)) := by
    intro i
    refine exposed (Clock.allMoment ?_)
    intro Y Γ π h t v
    have e : Term B.H (params {Clock.mark B}) (Clock.mark B) := available (.inl rfl)
    exact (v.matches i (o:=π) (h.term e)).imp (d t v (read_comp (z.expose _) h))
  have a : ∀ j, Q j := by
    apply Clock.induct Q f
    intro j ih U b
    exact step U (fun V k => ih _ (b ▸ Moment.strict k) V rfl)
  exact fun U => a _ _ rfl



namespace CapGame
variable (x₀ : CapGame T R H)
include x₀

theorem within (h : R U s) : Under H s := ((x₀.read _ _).mp h).2.2
theorem clear (h : R U s) : Clear T R s := ((x₀.read _ _).mp h).2.1
theorem fits (h : R U s) : Fits U s := ⟨(x₀.clear h).1,((x₀.read _ _).mp h).1⟩

theorem apply_at (h : Clear T R s) (q : Under U s) (l : U≤H) : R U s :=
  (x₀.read _ _).mpr ⟨q,h,q.more l⟩

theorem step (p : R U s) (c : Call R s k g) :
    ∃ d, Use m s k g d ∧ R U d := by
  obtain ⟨u,h,y⟩ := (x₀.read _ _).mp p
  obtain ⟨d,b,t⟩ := h.play c
  exact ⟨d,b,(x₀.read _ _).mpr ⟨b.deadline h.1 u,t,b.deadline h.1 y⟩⟩

theorem offer (p : Offer m s k g) (s₀ : Lawful m s) (c : Clear T R g) (w : Under H g) :
    Call R s k g := ⟨p,(x₀.read _ _).mpr ⟨p.bound s₀ c.1,c,w⟩⟩

theorem call (p : Offer m s k g) (s₀ : Lawful m s) (c : Clear T R g)
    (w : stamp m s (P B.A k)≤H) : Call R s k g :=
  x₀.offer p s₀ c ((p.bound s₀ c.1).more w)

theorem again (p : Offer m s k g) (s₀ : Lawful m s) (c : R U g) :
    Call R s k g := x₀.offer p s₀ (x₀.clear c) (x₀.within c)

end CapGame

#print axioms CapGame.earlier
#print axioms CapGame.step
end
end YNext.Inside.Language
