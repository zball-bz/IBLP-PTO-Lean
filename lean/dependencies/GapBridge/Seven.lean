import OneYTruth.Gap.GOne

/-!
# A uniform seven-band upper bound for the original thin theories

The finite compiler step refines the existential in Aux.compiles.
Adapted from OneYTruth/Gap/CompCompiler.lean of Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
The estimates below keep the band count instead of passing to a supremum.
-/
namespace OmegaY.PTO.Gap.FiniteBound
open Aux OmegaY.PTO.Gap.Comp OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA
open Thin.HeadClock.NameEval

theorem count {K r m : ℕ} (S : Signature K r m) (Q : Presentation)
    (d : Refute (theory S) (Aux.target Q)) :
    Challenge.Realizes (K+1) (r+4) Q.lt := by
  intro X order wf W strong
  obtain ⟨A⟩ := Anchors.frame W 0
  let D := max 20 (Finset.univ.sup fun i => (S.body i).shape.depth)
  have depth (i) : (S.body i).shape.depth ≤ D :=
    le_trans (Finset.le_sup (f:=fun i => (S.body i).shape.depth) (Finset.mem_univ i))
      (le_max_right _ _)
  let T : Setup K r m D X := ⟨W,strong,A,S,depth,le_max_left _ _,Q.lt⟩
  exact ⟨_,⟨machine Q.lt W.E (T.start Q rfl d)⟩⟩

theorem finite {K r : ℕ} {P : ℕ → ℕ → Prop} [IsWellOrder _ P]
    (h : Challenge.Realizes K r P) : Ordinal.type P ≤ mu K (r+1) := by
  obtain ⟨X,ord,wf,W,sh,eq,_⟩ := strong_fair K r
  obtain ⟨S,⟨M⟩⟩ := @h X ord wf W sh
  exact M.bound.trans_eq (eq.trans (Fair.type_eq_mu K r))

theorem estimate {K r m : ℕ} (S : Signature K r m) (Q : Presentation)
    (d : Refute (theory S) (Aux.target Q)) : Q.otp ≤ mu (K+1) (r+5) := by
  letI := Q.wo
  exact finite (count S Q d)

theorem upper (i : ℕ) : Original.pto i ≤ mu (i+2) 7 := by
  obtain ⟨f,h⟩ := Aux.Script.interpret (Schedule.elementary i) (Schedule.promotes i)
  apply csSup_le'
  rintro _ ⟨A,t,rfl⟩
  exact A.bound.trans (estimate (Script.laws f) A.full (Aux.transfer h t))

theorem strict (i : ℕ) : Original.pto i < b (i+3) := by
  have h := fixed_fair_lt (i+2) 6
  rw [Fair.type_eq_mu] at h
  exact (upper i).trans_lt h

theorem upper_dim (d : ℕ) (hd : 0 < d) :
    Original.G d hd ≤ mu (d+1) 7 ∧ mu (d+1) 7 < b (d+2) := by
  cases d with
  | zero => omega
  | succ n =>
    refine ⟨upper n,?_⟩
    simpa only [Fair.type_eq_mu] using (fixed_fair_lt (n+2) 6)

theorem one :
    Ordinal.type OneY.Numeric.GeneratedLt < Original.G 1 (by decide) ∧
    Original.G 1 (by decide) ≤ mu 2 7 ∧ mu 2 7 < b 3 :=
  ⟨Original.one_y_lt_G1,upper_dim 1 (by decide)⟩

#print axioms count
#print axioms estimate
#print axioms upper_dim
#print axioms one
end OmegaY.PTO.Gap.FiniteBound

