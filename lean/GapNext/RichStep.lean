/-
The fold on Hist.Code adapts OneYTruth/Gap/HistBound, Phyrion1343/
WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. The target syntax now permits
number and real binders with a varying family as oracle.
-/
import GapNext.RichPhase

/-! Interpret the actual elementary schedule formula over the old carrier. A history
atom consults the low relation supplied by the current family variable. Quantifying
over objects uses only real and number binders. -/
namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
    {A : SetTree.Arithmetic B.pred (Arithmetic.Reals B)} {P Q : X → Prop}

open Reduct Thin Thin.HeadClock
noncomputable section
variable {G : Local.Ground B}

abbrev Rel (G : Local.Ground B) := Time G → Item G → Prop

def LowRead (G : Local.Ground B) (Γ : Ctx B X) (g : X → Rel G) :=
  ∀ {Y : Type} {Δ : Ctx B Y} (π : Y → X), Map Δ Γ π →
    ∀ {i : Y → Time G} {z : Y → Item G}, Vis G Δ i → Obs G Δ z →
      Simple Δ (fun y => g (π y) (i y) (z y))

theorem LowRead.comp {g : X → Rel G} (a : LowRead G Γ g) (m : Map Δ Γ π) :
    LowRead G Δ (g ∘ π) := fun _ l => a _ (m.trans l)

open Thin.HeadClock.OldDef (At)
open Thin.HeadClock.OldDef.Hist (extend graph_mark mark at_mark)

theorem eval_code (p : OldDef.Hist.Code 2) {s : X → ℕ → Item G}
    {g : X → Rel G} (a : LowRead G Γ g) (t : ∀ i, Obs G Γ (fun x => s x i)) :
    Simple Γ (fun x => p.eval (extend (base G) (g x)) (s x)) := by
  induction p generalizing X with
  | basic p m e => exact lower (G:=G) (BoundedDef.Def.head (H G) m (fun i x => s x (e i)) (fun i => t _))
  | neg _ ih => exact (ih a t).neg
  | both _ _ ih jh => exact (ih a t).and (jh a t)
  | read u x =>
    refine quantTime ?_
    intro Y Δ π l i d
    have b := visible_map G l
    refine Simple.and (lower (G:=G) ?_) (a π l (i:=i) (z:=fun y => s (π y) x) d (b.term (t x)))
    exact (BoundedDef.Def.finite (H G).carrier
      (p:=fun j y => mark (base G) (i y) j = s (π y) (u j))
      (fun j => graph_mark (B:=base G) (i:=i) (z:=fun y => s (π y) (u j))
        d (b.term (t (u j))) j)).congr fun _ => funext_iff.symm
  | ex _ ih =>
    refine exOld ?_
    intro Y Δ π m z v
    refine ih (s:=fun y => OldDef.Hist.cons (z y) (s (π y))) (a.comp m) ?_
    rintro (_|j)
    · exact known_term v
    exact (visible_map G m).term (t j)

theorem body {F : OldDef.Hist.Body 0} (h : OldDef.Hist.Elementary F)
    {i : X → Time G} {z : X → Item G} {g : X → Rel G}
    (a : Vis G Γ i) (t : Obs G Γ z) (r : LowRead G Γ g) :
    Simple Γ (fun x => F (base G) (i x) (z x) (g x)) := by
  classical
  let Y := fun B => At 0 B × OldDef.Obj B
  let Δ := NameCode.scope (X:=Y) (base G) (available G Γ) (fun x => (i x,z x))
  have l : OldDef.Moment Δ (fun _ x => x.1) := ⟨⟨a.lead,a.ords⟩,a.depth,a.slot⟩
  have w : OldDef.Term Δ (fun _ x => x.2) := t
  obtain ⟨q,e,b,v⟩ := h l w
  let s := fun x j => if q.used j then e j (base G) (i x,z x) else NatPlus.wObj (H G)
  have u (j) : Obs G Γ (fun x => s x j) := by
    by_cases k : q.used j
    · simp only [s,if_pos k]
      exact b j k
    simp only [s,if_neg k]
    exact BoundedDef.Term.const _
  refine (eval_code q (s:=s) r u).congr fun x => ?_
  have f := v (base G) (i x,z x) (extend (base G) (g x))
  dsimp only at f
  rw [at_mark] at f
  exact (q.same _ (fun j h => if_pos h)).trans f

#print axioms eval_code
#print axioms body
end
end GapStudy.GapNext.Rich

