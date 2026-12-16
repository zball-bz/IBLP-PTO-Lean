import Carry.OpenGuard
import OneYTruth.BareGap
import IBLPHistory.Induct
import PanelA.Carry

/-!
The arithmetic truth elimination is the finite-fact argument of
OneYTruth/BareGap/Guard.lean, accessed through Carry.OpenGuard.
Adapted from Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be,
Apache-2.0, see ../LICENSE-WO-PTO-Lean.

This interface uses the *global bare* theory itself. True arithmetic
is allowed only in the intermediate test model. The final strict
ordinal comparison does not add a truth scheme to the calibrated theory.
-/
namespace YNext.Inside
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Formula Function Levels Check Bare
open GapStudy GapStudy.History GapStudy.ThreeSort.Local
open IBLP IBLP.WF030
open scoped Classical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {P : Presentation}
variable {X : Diagram}


def plusTrue (n : ℕ) := plus n ∪ Bare.ax '' numberTruth

theorem pure {φ : Formula} (e : φ∈plusTrue n) : φ.firstOrder := by
  rcases e with e|⟨_,_,rfl⟩
  · exact plus_pure e
  exact ax_pure _

theorem old_test {φ : Formula} (e : φ∈plus n) : TestExtension.Original φ := by
  rcases e with e|rfl
  · exact e.original
  simp [plusAx,tag,TestExtension.Original,TestExtension.numeral,Index.times,TestExtension.op,
    Reglue.orig_strict,anchor,alt,TestExtension.atRow]

theorem name (M : Ground V) (s : Global M.toHeadData n) :
    ∃ K : Ground (TestExtension.extend M.toHeadData), Global K.toHeadData n ∧
      BareRun.Named K.toHeadData := by
  letI : Nonempty U := ⟨M.omega⟩
  obtain ⟨K,t⟩ := (plus_models (V := TestExtension.extend M.toHeadData) n).mp
    (fun p e => (TestExtension.valid (TestExtension.agrees _) (old_test e)).mp
      ((plus_models n).mpr ⟨M,s⟩ p e))
  exact ⟨K,t,TestExtension.extension_named _ _⟩

structure Case (n : ℕ) where
  U : Type
  V : ℕ→U→U→Prop
  M : Ground V
  global : Global M.toHeadData n
  names : BareRun.Named M.toHeadData
  truth : ModelOf numberTruth (Tests V) (Reals V)
  raw : Raw (Tests V)
  numbers : letI := Canonical.numOrder M.toHeadData; KeyDecode.Numbers raw
  law : PA.PairLaw raw (PA.numbers raw)
  mix : NatPlus.Mixed M.toHeadData raw

namespace Case
variable (B : Case n)
abbrev H := B.M.toHeadData
abbrev N := Num B.V
abbrev W := Tests B.V
abbrev Real := Reals B.V
instance inhab : Nonempty B.U := ⟨B.M.omega⟩
instance numbers_exist : Nonempty B.N := ⟨B.raw.zero⟩
abbrev A : Arith.World where
  N := B.N
  pred := B.W
  raw := B.raw
  truth := by
    intro p h ρ
    obtain ⟨Y,y⟩ := B.truth.existsSet
    have u := B.truth.base p (.number h) ρ (fun _ => Y) (fun _ => y)
    exact (p.forget_real h.1 _ _ (fun _ => False) ρ _).mpr
      ((p.forget_real h.1 _ _ (fun _ => False) ρ _).mp u)

theorem linear (P : Presentation) :
    IsStrictTotalOrder {x // Descent.inside B.W none x}
      (fun x y => B.W (indexOf P.index) x.val y.val) := by
  have h := B.truth.transfer (fun _ => False)
  let r := indexOf P.index
  have a : IsStrictTotalOrder ℕ (standard r) := by
    rw [standard_order];letI := P.wo;infer_instance
  open Transfer Fml in
    have t := h.truth (all' 0 (all' 1 (arr (Fml.rel r 0 1).neg
      (arr (Fml.rel r 1 0).neg (.eq 0 1))))) (by simp [arr,all',Fml.Pure])
      (by simp [Transfer.real_all,real_arr,Fml.Real];exact a.trichotomous) (fun _ => B.raw.zero)
    have v := h.truth (all' 0 (Fml.rel r 0 0).neg)
      (by simp [all',Fml.Pure]) (by simp [all',Fml.Real];exact a.irrefl) (fun _ => B.raw.zero)
    have z := h.truth (all' 0 (all' 1 (all' 2 (arr ((Fml.rel r 0 1).and (Fml.rel r 1 2)) (Fml.rel r 0 2)))))
      (by simp [all',arr,Fml.Pure]) (by simp [Transfer.real_all,real_arr,Fml.Real];exact a.trans)
      (fun _ => B.raw.zero)
    simp only [Transfer.real_all,real_arr,Fml.Real,update_self,update_of_ne (by decide : (0:ℕ)≠1),
      update_of_ne (by decide : (0:ℕ)≠2),update_of_ne (by decide : (1:ℕ)≠2)] at t v z
    exact { irrefl := fun x => v x.val
            trans := fun x y w a b => z x.val y.val w.val ⟨a,b⟩
            trichotomous := fun x y u w => Subtype.ext (t _ _ u w) }
end Case

theorem via_models (s : Sound X) (term : ∀ B : Case n, Valid B.W B.Real (terminateAx X)) :
    proves (plusTrue n) (Declared.ofFull (History.Forest.full X s)) := by
  apply (proof_iff (fun _ h => pure h) _).mpr
  intro U inst V hyp
  obtain ⟨M,t⟩ := (plus_models n).mp (fun _ h => hyp _ (.inl h))
  obtain ⟨K,z,g⟩ := name M t
  have tr : ModelOf numberTruth (Tests (TestExtension.extend M.toHeadData))
      (Reals (TestExtension.extend M.toHeadData)) := by
    refine ⟨g.frame.aca.existsSet,?_⟩
    intro p e
    cases e with
    | number h =>
      rw [Eliminate.tests_eq]
      exact (valid_translation M.toHeadData p).mp (hyp _ (.inr ⟨p,h,rfl⟩))
    | induction => exact g.frame.aca.base _ .induction
    | comp a b => exact g.frame.aca.base _ (.comp a b)
  obtain ⟨A,b,c,d,_⟩ := g.arithmetic
  let B : Case n := ⟨U,_,K,z,g,tr,A,b,c,d⟩
  letI : Nonempty (Num B.V) := ⟨B.raw.zero⟩
  have v := History.forest_ti s B.truth (term B)
  apply (valid_wo M.toHeadData _).mpr
  unfold Holds
  rw [←Eliminate.tests_eq]
  refine ⟨B.linear (History.Forest.full X s),?_⟩
  intro Y h p x _
  exact v Y h (fun i e => p i trivial fun j _ a => e j a) x

theorem bound (s : Sound X) (hn : 0<n)
    (term : ∀ B : Case n, Valid B.W B.Real (terminateAx X)) :
    Shift.R X<seedRank (n+1) := by
  obtain ⟨P,_,p,h⟩ := Reglue.larger_in (Γ:=plus n) (fun _ h => .inl h)
    (fun _ b => plus_pure b) (History.Forest.effective s) (via_models s term)
  exact (History.Forest.dominates s).trans
    (h.trans ((Declared.full_le P).trans_lt (global_strict hn p)))

#print axioms Case.A
#print axioms via_models
#print axioms bound
end
end YNext.Inside
