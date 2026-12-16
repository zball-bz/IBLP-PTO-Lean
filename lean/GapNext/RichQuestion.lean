import GapNext.RichPayload

/-! A single genuine low formula, with the prefix family in the designated
argument slot, computes the schedule query. The zero block is read directly. -/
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
open Windowed NameEval NameEval.Schedule

variable {b : Limit (H G)}
namespace Listing
variable (L : Listing G b) {i j k : B.N} {p q : Time G}

def early (p : Time G) (z : Item G) :=
  Schedule.Blocks.early (base G) p z (fun _ _ => False)

def Cells (F : B.F) (p : Time G) (z : Item G) :=
  early p z ∨ ∃ i x, L.Numbered i p ∧ Payload G x z ∧ Weak.Bit G F i x

def Question (F : B.F) (i : B.N) (x : B.R) :=
  ∃ p z, L.Numbered i p ∧ Payload G x z ∧ process 0 (base G) p z (L.Cells F)

theorem early_low {p : X → Time G} {z : X → Item G} (a : Vis G Γ p) (w : Obs G Γ z) :
    Simple Γ (fun x => early (p x) (z x)) :=
  body (F:=Schedule.Blocks.early) (g:=fun _ _ _ => False) Schedule.Blocks.early_def a w
    (fun _ _ => by intro _ _ _ _;exact Simple.bot _)

theorem cells_low {f : X → B.F} {p : X → Time G} {z : X → Item G}
    (v : Term Γ.fam f) (a : Vis G Γ p) (w : Obs G Γ z) :
    Simple Γ (fun x => L.Cells (f x) (p x) (z x)) := by
  refine Simple.or (early_low a w) ?_
  refine Local.exN ?_
  intro Y Δ π m i t
  refine Local.exR ?_
  intro Z Θ ρ n x h
  have s := m.trans n
  exact (L.numbered_low (n.num t) (a.comp _ (visible_map G s))).and
    ((payload_low h (carry (unpack w) s)).and (bit_low G (s.fam v) (n.num t) h))

theorem reads {f : X → B.F} (v : Term Γ.fam f) : LowRead G Γ (L.Cells ∘ f) :=
  fun _ m _ _ a t => L.cells_low (m.fam v) a t

theorem step : Weak.Step L.Question := by
  refine Weak.step ?_
  intro X Γ f i x a u v
  refine quantTime ?_
  intro Y Δ π m p t
  refine exOld ?_
  intro Z Θ ρ n z h
  have w := t.comp ρ (visible_map G n)
  let k := m.trans n
  exact (L.numbered_low (k.num u) w).and
    ((payload_low (k.real v) h).and
      (body (F:=process 0) (g:=L.Cells ∘ f ∘ π ∘ ρ) (Schedule.elementary 0) w
        (known_term h) (L.reads (k.fam a))))

#print axioms cells_low
#print axioms step
end Listing
end
end GapStudy.GapNext.Rich

