import KPLevels.PhaseClock

/-! Generalize the low interpretation and readback from
GapNext.RichStep and GapNext.RichRegister to k+1 ordinal
coordinates. The original Hist.Code operations come from
Phyrion1343/WO-PTO-Lean, b4dc2463930f30eea58652e6055ad94e9380e1be,
Apache-2.0. See ../LICENSE-WO-PTO-Lean. -/
namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
open Reduct Thin Thin.HeadClock
noncomputable section
variable {G : Local.Ground B}
open Windowed NameEval NameEval.Schedule
namespace Wide
variable {k : ℕ}
attribute [local instance] ordNum
abbrev Rel (G : Local.Ground B) (k : ℕ) := Moment G k → Item G → Prop

def LowRead (G : Local.Ground B) (Γ : Ctx B X) (g : X → Rel G k) :=
  ∀ {Y : Type} {Δ : Ctx B Y} (π : Y → X), Map Δ Γ π →
    ∀ {i : Y → Moment G k} {z : Y → Item G}, Seen G Δ i → Obs G Δ z →
      Simple Δ (fun y => g (π y) (i y) (z y))

theorem LowRead.comp {g : X → Rel G k} (a : LowRead G Γ g) (m : Map Δ Γ π) :
    LowRead G Δ (g ∘ π) := fun _ l => a _ (m.trans l)

open Thin.HeadClock.OldDef (At)
open Thin.HeadClock.OldDef.Hist (extend graph_mark mark at_mark)

theorem eval_code (p : OldDef.Hist.Code (k+2)) {s : X → ℕ → Item G}
    {g : X → Rel G k} (a : LowRead G Γ g) (t : ∀ i, Obs G Γ (fun x => s x i)) :
    Simple Γ (fun x => p.eval (extend (base G) (g x)) (s x)) := by
  induction p generalizing X with
  | basic p m e => exact lower (G:=G) (BoundedDef.Def.head (H G) m (fun i x => s x (e i)) (fun i => t _))
  | neg _ ih => exact (ih a t).neg
  | both _ _ ih jh => exact (ih a t).and (jh a t)
  | read u x =>
    refine some_time ?_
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

theorem body {F : OldDef.Hist.Body k} (h : OldDef.Hist.Elementary F)
    {i : X → Moment G k} {z : X → Item G} {g : X → Rel G k}
    (a : Seen G Γ i) (t : Obs G Γ z) (r : LowRead G Γ g) :
    Simple Γ (fun x => F (base G) (i x) (z x) (g x)) := by
  classical
  let Y := fun B => At k B × OldDef.Obj B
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

def Uniform (G : Local.Ground B) (R : Rel G k) :=
  ∀ {Y : Type} {Δ : Ctx B Y} {i : Y → Moment G k} {z : Y → Item G},
    Seen G Δ i → Obs G Δ z → Simple Δ (fun y => R (i y) (z y))

theorem collect {R : Rel G k} (r : Uniform G R) : ReadsPhase (H G) (X:=Unit) ∅ (fun _ => R) := by
  let P := fun y => ∃ i z, Phases.key (H G) i z = y ∧ R i z
  have d : ∀ {X : Type} {Γ : Ctx B X} (f : X → Item G), Known G Γ f → Simple Γ (P ∘ f) := by
    intro X Γ f l
    refine some_time ?_
    intro Y Δ π m i t
    refine exOld ?_
    intro Z Θ ρ b z s
    have v := t.comp ρ (visible_map G b)
    have u := known_term s
    exact (lower (G:=G) (Phases.key_def (i:=i ∘ ρ) (z:=z) (y:=f ∘ π ∘ ρ) v u
      (known_term (carry l (m.trans b))))).and (r (i:=i ∘ ρ) (z:=z) v u)
  obtain ⟨u,j⟩ := to_bound d
  intro X Ω π _ i z a t
  have k : BoundedDef.Def (V G) Ω (fun x => ∃ y : Item G,
      Phases.key (H G) (i x) (z x)=y ∧ Mem (V G) y.val u) := by
    refine HullTriangle.exOld (H G) ?_
    intro Y Δ ρ m y l
    exact (Phases.key_def (i:=i ∘ ρ) (z:=z ∘ ρ) (y:=y) (a.comp _ m) (m.term t) l).and
      (BoundedDef.Def.mem l (.const u))
  refine k.congr fun x => ?_
  constructor
  · rintro ⟨_,rfl,h⟩
    obtain ⟨i',z',e,v⟩ := (j _).mp h
    obtain ⟨rfl,rfl⟩ := Phases.key_inj e
    exact v
  intro h
  exact ⟨_,rfl,(j _).mpr ⟨_,_,rfl,h⟩⟩

#print axioms body
#print axioms collect
end Wide
end
end GapStudy.GapNext.Rich
