import YNext.MultiScript

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {u₀ z₀ : Y→B.U} {r₀ t₀ : Y→Index B m}
variable {a₀ b₀ : Moment B m} {s t p : Index B m} {R S : Table B m}
variable {A C : Y→Table B m}


/-! At a fixed vector address only the three finite labels can be read.
Expand dependencies among the labels at the same address by three
substitutions. An arbitrary smaller vector retains its full payload. -/

def Split (a : Moment B m) (R S : Table B m) : Table B m :=
  fun b x => Active b ∧ ((b.index<a.index ∧ R b x) ∨
    (b.index=a.index ∧ b.slot<a.slot ∧ S b x))

theorem split_known (a : Seen B Γ τ) (r : Knows B Γ A) (s : Knows B Γ C) :
    Knows B Γ (fun y => Split (τ y) (A y) (C y)) := by
  intro Z Δ π h v x b t
  have d := a.comp h
  exact b.active.and (((b.index.lt d.index).and (r π h v x b t)).or
    ((b.index.eq d.index).and ((ltFin b.phase d.phase).and (s π h v x b t))))

namespace Script

def round (F : Script B m) : ℕ→Table B m→Table B m
  | 0, _ => fun _ _ => False
  | l+1, R => fun a x => F.body a x (Split a R (F.round l R))

variable (F : Script B m)

theorem known_round (d : Knows B Γ A) (l : ℕ) :
    Knows B Γ (fun y => F.round l (A y)) := by
  induction l with
  | zero => exact fun _ _ _ _ _ _ _ _ => Def.constProp _ _
  | succ l ih =>
    intro Z Δ π h a x v t
    exact F.small a x _ v t (split_known v
      (fun _ _ _ q => d _ (h.trans q)) (fun _ _ _ q => ih _ (h.trans q)))

def step (R : Table B m) (t : Moment B m) (x : B.O) := F.round 3 R t x

theorem refer (l : ℕ) (a : Moment B m)
    (c : ∀ b, Active b → b.index<a.index → ∀ x, R b x ↔ S b x) :
    ∀ x, F.round l R a x ↔ F.round l S a x := by
  induction l generalizing a with
  | zero => exact fun _ => Iff.rfl
  | succ l ih =>
    have eq : Split a R (F.round l R)=Split a S (F.round l S) := by
      funext b x
      apply propext
      refine and_congr_right fun active => or_congr (and_congr_right (fun h => c b active h x))
        (and_congr_right fun e => and_congr Iff.rfl ?_)
      exact ih b (fun t w h => c t w (h.trans_eq e)) x
    intro x
    simp only [round,eq]

theorem steady (l : ℕ) (a : Moment B m) (b : a.slot.val<l) :
    ∀ x, F.round (l+1) R a x ↔ F.round l R a x := by
  induction l generalizing a with
  | zero => omega
  | succ l ih =>
    have eq : Split a R (F.round (l+1) R)=Split a R (F.round l R) := by
      funext t x
      apply propext
      refine and_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl (and_congr_right fun h => ?_)))
      exact ih t (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ b)) x
    intro x
    change F.body a x (Split a R (F.round (l+1) R)) ↔ F.body a x (Split a R (F.round l R))
    rw [eq]

theorem equation (p : ∀ t, Active t → ∀ x, R t x ↔ F.step R t x) :
    ∀ a x, F.step R a x ↔ F.body a x (Until a (F.step R)) := by
  intro a x
  have eq : Split a R (F.round 3 R)=Until a (F.step R) := by
    funext t y
    apply propext
    rw [Split,Until,time_index]
    constructor
    · rintro ⟨h,⟨b,d⟩|⟨b,v,d⟩⟩
      · exact ⟨.inl b,h,(p t h y).mp d⟩
      exact ⟨.inr ⟨b,v⟩,h,d⟩
    rintro ⟨b|⟨b,l⟩,h,d⟩
    · exact ⟨h,.inl ⟨b,(p t h y).mpr d⟩⟩
    exact ⟨h,.inr ⟨b,l,d⟩⟩
  exact (F.steady (R:=R) 3 a a.slot.isLt x).symm.trans
    (show F.body a x (Split a R (F.round 3 R)) ↔ _ by rw [eq])

end Script
#print axioms Script.equation
end
end YNext.Inside.Language.Multi
