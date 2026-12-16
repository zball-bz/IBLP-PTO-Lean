import StrongUpper.OldEquation

/-! Compare a prefix table with a given ambient solution by
induction on the first old ordinal carrying a disagreement. No
external well-foundedness of this ordinal sort is used. -/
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

def Previous (c : B.O) (f : EarlierRows B m) (i : Fin m) (R : Table B m) :=
  ∀ j, j < i → ∀ x, Domain c x → (Domain (f j) x ↔ R j x)

def Echo (c : B.O) (R : Table B m) (i : Fin m) (P : B.O→Prop) (q : Stage B) :=
  ∀ x, Domain c (key q x) → (P (key q x) ↔ R i (key q x))

def CorrectAt (c : B.O) (_f : EarlierRows B m) (i : Fin m) (p : Expr B m)
    (R : Table B m) :=
  ∀ t x, Domain c (key t x) → (R i (key t x) ↔
    p.read (Domain c) (clip R i (stamp t)) (key t x))

variable {R : Table B m} {F : Script B m} {f : EarlierRows B m}
    {p : Expr B m} {q s : Stage B} {P : B.O→Prop} {g : B.O}

theorem CorrectAt.of_reflect (d : Runs F R) (u : Hull B c)
    (e : Reflect (clip R i) (F i) c) : CorrectAt c f i (F i) R :=
  fun _ _ h => (d.read ..).trans (e _ _ (u.first h) h).symm

theorem next_correct {x : B.O} (h : CorrectAt c f i p R) (e : Previous c f i R)
    (v : ∀ t, t<q → Echo c R i P t) (a : Domain c (key q x)) :
    current c f i p P q x ↔ R i (key q x) := by
  refine Iff.trans (p.agree ?_ a) (h q x a).symm
  intro j z u
  refine and_congr_right ?_
  rintro (l|⟨rfl,b,y,rfl,m⟩)
  · rw [patch,if_neg l.ne];exact e _ l _ u
  rw [patch,if_pos rfl]
  exact v _ m _ u

theorem stage_induct (P : Stage B→Prop)
    (d : ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄, Rich B Γ → ∀ t : Y→Stage B,
      Time B Γ t → Def B.H Γ (fun x => P (t x)))
    (step : ∀ q, (∀ t, t<q → P t) → P q) : ∀ t, P t := by
  have z : BoundedDef.Def B.V {mark B} P :=
    external (d (rich _) id (.inl (Or.inl rfl)))
  intro t
  by_contra no
  obtain ⟨q,m,v⟩ := HullTriangle.least_ord z.neg ⟨t,no⟩
  exact m (step _ (fun _ l => of_not_not (v _ l)))

theorem past (d : External R) (i : Fin m) (c g : B.O) (h : Rich B Γ)
    {t : Y→Stage B} (u : Time B Γ t) :
    Def B.H Γ (fun y => Echo c R i (Domain g) (t y)) := by
  refine allObj ?_
  intro Z Δ π a x e
  have q := code_box ((period u).comp _ a) e
  exact (member q (object_const c)).imp ((member q (object_const g)).iff (d h _ a i _ q))

theorem Part.correct (a : Part c f i p g s) (d : External R)
    (b : CorrectAt c f i p R) (e : Previous c f i R) (v : q≤s) :
    Echo c R i (Domain g) q := by
  suffices t : ∀ q, q≤s → Echo c R i (Domain g) q from t _ v
  refine stage_induct _ ?_ ?_
  · intro Y Γ r t h
    have k : Time B Γ (fun _ => s) := Term.const _ (.old (stamp s).property)
    exact (le_time h k).imp (past d _ _ _ r h)
  intro t ih l y m
  exact (a _ l _ m).trans (next_correct b e (fun _ h => ih _ h (h.le.trans l)) m)

#print axioms Part.correct
end
end GapStudy.GapNext.StrongUpper
