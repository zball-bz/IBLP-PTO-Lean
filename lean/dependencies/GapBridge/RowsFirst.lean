import GapBridge.RowsHistory
import OneYTruth.Gap.HullTriangle

/-!
Generalization to arbitrary positive external dimension.
Adapted from OneYTruth/Gap/GOneFirst.lean in Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Thin.ParameterRows
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {k : ℕ} {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {H : HeadData V} {A : Raw (Tests V)} {n : Num V}


variable {T : Fin 1 → U} {R : Edges H k} {δ : Axis H}
    {N : Num V} {G : PacketTower.Data H (k+1) N} {o : U}

def DiffAt (R : Edges H k) (δ : Axis H) (s : Idx H k) :=
  s.target = a H ∧ Difference R (a H) δ (price s)

theorem diff_small (rep : Represents H A T R) (l : δ < a H) :
    RowRec.Small H (DiffAt R δ) := by
  intro X Γ s v
  refine (Eval.axis_eq v.target (Eval.constAxis _)).and ?_
  have d : Def V Γ (fun t => ∃ x : HeadClock.O H, x.val < δ ∧
      ¬ (R (price (s t)) x.val δ ↔ R (price (s t)) x.val (a H))) := by
    refine HullTriangle.exOrd ?_
    intro Y Δ π m x u
    have y : Point H Δ (fun z => (x z).val) := Eval.axis u
    have q := (v.comp m).keyVar
    refine (Eval.axis_lt y (Eval.constAxis _)).and (Def.neg ?_)
    refine (v.comp m).split (P := fun z j =>
      R (InternalHull.Price j (key (s (π z)))) (x z).val δ ↔
        R (InternalHull.Price j (key (s (π z)))) (x z).val (a H)) ?_
    intro j
    exact (Def.edge rep j q y (Eval.constAxis δ) (fun z => (x z).property)).iff
      (Def.edge rep j q y (Eval.constAxis (a H)) (fun z => (x z).property))
  exact d.congr fun _ => ⟨fun ⟨x,h⟩ => ⟨_,h⟩,
    fun ⟨x,a,b⟩ => ⟨⟨x,a.trans l⟩,a,b⟩⟩

theorem diff_index (rows : Restricted H n A R) (l : δ < a H)
    {p : Prices H k} (d : Difference R (a H) δ p) :
    ∃ s : Idx H k, Good n s ∧ s.target = a H ∧ price s = p := by
  letI := numOrder H
  obtain ⟨x,lx,v⟩ := d
  have h : Allowed n p ∧ PTO.Fits (ofLex p).2 x := by
    by_cases c : R p x δ
    · have t := (rows δ l.le p x).mp c
      exact ⟨t.1,t.2.2.1⟩
    have b : R p x (a H) := Classical.byContradiction fun h =>
      v ⟨fun w => (c w).elim,fun w => (h w).elim⟩
    have t := (rows _ le_rfl p x).mp b
    exact ⟨t.1,t.2.2.1⟩
  let s := encode (a H) (ofLex p).1 (ofLex p).2
  have e : key s = (ofLex p).2 := key_encode _ _ fun i z k =>
    (h.2.2 i z k).trans_lt (lx.trans l)
  have k : PTO.Fits (key s) x := e.symm ▸ h.2
  exact ⟨s,⟨h.1,digit_low (s:=s) (lx.trans l) k⟩,rfl,by unfold price; rw [e]; rfl⟩

theorem first_diff (L : Schedule G n o) (rep : Represents H A T R)
    (rows : Restricted H n A R) (l : δ < a H) : FirstDiff R (a H) δ := by
  intro someDiff
  by_contra none
  have no : ∀ s, Good n s → ¬DiffAt R δ s := by
    refine L.induction (P := fun s => ¬DiffAt R δ s) ?_ ?_
    · intro X Γ t h; exact (diff_small rep l h).neg
    intro s _ ih bad
    apply none
    refine ⟨price s,bad.2,?_⟩
    intro q e d
    obtain ⟨t,g,a',b⟩ := diff_index rows l d
    exact ih t g (earlier.mpr (.inr ⟨a'.trans bad.1.symm,b.symm ▸ e⟩)) ⟨a',b.symm ▸ d⟩
  obtain ⟨p,d⟩ := someDiff
  obtain ⟨s,g,e,rfl⟩ := diff_index rows l d
  exact no s g ⟨e,d⟩

#print axioms first_diff
end OmegaY.PTO.Gap.Thin.ParameterRows
