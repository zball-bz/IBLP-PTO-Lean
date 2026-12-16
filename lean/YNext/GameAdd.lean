import YNext.GameLong

/-! Adding a single point to the visible route, even if the raw
diagram also grows by hidden rows. -/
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

variable {n₀ p₀ q₀ : B.N}


def Carries (m : ℕ) (s d : B.O) := ∀ i, listed s i → stamp m d i=stamp m s i

structure Extend (s d : B.O) (U : Moment B (m+1)) : Prop where
  step : Tack B.A (sheet s) (sheet d)
  framed : Framed m d
  keep : Carries m s d
  placed : stamp m d (nxt B.A (sheet s))=U

structure Added (s d : B.O) (U : Moment B (m+1)) : Prop extends Extend s d U where
  legal : Lawful m d

theorem view_Carries (m : ℕ) (b : Object B Γ u) (c : Object B Γ v) :
    Def B.H Γ (fun y => Carries m (u y) (v y)) := by unfold Carries;inside_form

theorem view_Added (b : Object B Γ u) (c : Object B Γ v) (d : Seen B Γ t₁) :
    Def B.H Γ (fun y => Added (u y) (v y) (t₁ y)) := by
  have h : Def B.H Γ (fun y => Tack B.A (sheet (u y)) (sheet (v y)) ∧
      Framed m (v y) ∧ Carries m (u y) (v y) ∧
      stamp m (v y) (nxt B.A (sheet (u y)))=t₁ y ∧ Lawful m (v y)) := by inside_form
  exact h.congr fun _ => ⟨fun ⟨a,b,c,d,e⟩ => ⟨⟨a,b,c,d⟩,e⟩,
    fun g => ⟨g.step,g.framed,g.keep,g.placed,g.legal⟩⟩

theorem Lawful.extend (v : Lawful m s) (t : Tack B.A (sheet s) i) (h : Live B.A i)
    (U : Moment B (m+1)) : ∃ d, sheet d=i ∧ Extend s d U := by
  obtain ⟨d,b,x,c⟩ := lay s (nxt B.A (sheet s)) U h.1.stem
  refine ⟨d,x,by rw [x];exact t,b,?_,?_⟩
  · intro j q
    have e : listed d j := by unfold listed;rw [x];exact t.inOld v.stem q
    exact (c _ e).trans (if_neg (v.stem.below q).ne)
  have e : listed d (nxt B.A (sheet s)) := by unfold listed;rw [x];exact t.last.right
  exact (c _ e).trans (if_pos rfl)

theorem Carries.refl (m : ℕ) (s : B.O) : Carries m s s := fun _ _ => rfl
theorem Added.tip (h : Added s d U) : stamp m d (Arith.Moves.tip B.A (sheet d))=U :=
  (congrArg _ h.step.endAt).trans h.placed

theorem Added.uniq (a : Added s d U) (b : Added s f U) (e : sheet d=sheet f) : d=f := by
  apply a.framed.uniq b.framed e
  intro i q
  rcases a.step.marked _ q with h|rfl
  · exact (a.keep _ h).trans (b.keep _ h).symm
  exact a.placed.trans b.placed.symm

#print axioms Lawful.extend
end
end YNext.Inside.Language
