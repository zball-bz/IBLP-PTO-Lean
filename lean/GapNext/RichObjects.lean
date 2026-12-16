/-
Adapted from OneYTruth/Gap/AuxSets.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Here ground predicates use
the low language of a three-sorted model with arbitrary family parameters.
-/
import GapNext.RichPred
/-! Expanded separation and induction for internally coded sets, and
quantification over the quotient using only number and real variables. -/
namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
    {A : SetTree.Arithmetic B.pred (Arithmetic.Reals B)} {P Q : X → Prop}

open SetTree (Expr Obj Point Visible elem mem node)
variable (h : LowCA B)

abbrev Object (Γ : Ctx B X) (f : X → Obj A) := Expr (Γ.old) f

theorem exPoint {P : X → Obj A → Prop}
    (d : ∀ {Y : Type} {Δ : Ctx B Y} (π : Y → X), Map Δ Γ π →
      ∀ p : Y → Point A, Visible (Δ.old) p → Simple Δ (fun y => P (π y) (elem (p y)))) :
    Simple Γ (fun x => ∃ z, P x z) := by
  have f : Simple Γ (fun x => ∃ r : B.R, ∃ i : B.N, ∃ h : Induct (Arithmetic.Reals B) (SetTree.Edge A (oldReal B r)),
      P x (node ⟨oldReal B r,h⟩ i)) := by
    refine exR ?_
    intro Y Δ π m r l
    refine exN ?_
    intro Z Θ ρ n i k
    let T (z : Z) := Induct (Arithmetic.Reals B) (SetTree.Edge A (oldReal B (r (ρ z))))
    let q (z : {z // T z}) : Point A := ⟨⟨oldReal B (r (ρ z.val)),z.property⟩,i z.val⟩
    have v : Visible (restrict Θ T).old q :=
      ⟨old_of_term (Γ:=restrict Θ T) ((n.real l).sub T),k.sub T⟩
    have t : Simple Θ T := Simple.of_old (SetTree.Def.induct A (old_of_term (n.real l)))
    exact guard t (d _ ((m.trans n).trans (sub Θ T)) q v)
  refine f.congr fun x => ⟨fun ⟨_,_,_,p⟩ => ⟨_,p⟩,?_⟩
  rintro ⟨z,p⟩
  obtain ⟨⟨⟨r,h⟩,i⟩,rfl⟩ := SetTree.points z
  obtain ⟨u,rfl⟩ := (oldReal_faithful B).2 r
  exact ⟨u,i,h,p⟩

theorem exObj {P : X → Obj A → Prop}
    (d : ∀ {Y : Type} {Δ : Ctx B Y} (π : Y → X), Map Δ Γ π →
      ∀ z : Y → Obj A, Object Δ z → Simple Δ (fun y => P (π y) (z y))) :
    Simple Γ (fun x => ∃ z, P x z) :=
  exPoint fun π m _ v => d π m _ v.expr

theorem allObj {P : X → Obj A → Prop}
    (d : ∀ {Y : Type} {Δ : Ctx B Y} (π : Y → X), Map Δ Γ π →
      ∀ z : Y → Obj A, Object Δ z → Simple Δ (fun y => P (π y) (z y))) :
    Simple Γ (fun x => ∀ z, P x z) :=
  (exObj (P:=fun x z => ¬P x z) fun i m z t => (d i m z t).neg).neg.congr fun _ => by simp

def Class (P : Obj A → Prop) :=
  ∀ {X : Type} {Γ : Ctx B X} {f : X → Obj A}, Object Γ f → Simple Γ (P ∘ f)

include h
theorem Class.induct {P : Obj A → Prop} (d : Class P)
    (s : ∀ x, (∀ y, mem y x → P y) → P x) : ∀ x, P x := by
  apply SetTree.induction _ s
  intro g
  refine close h ?_
  intro X Γ f l
  exact d (SetTree.node_def (Γ.old) g f l).expr

theorem Class.separate {P : Obj A → Prop} (d : Class P) (x : Obj A) :
    ∃ y, ∀ z, mem z y ↔ mem z x ∧ P z := by
  obtain ⟨⟨g,j⟩,rfl⟩ := SetTree.points x
  have s : (Arithmetic.Reals B) (fun i => SetTree.Link g i j ∧ P (node g i)) := by
    refine close h ?_
    intro X Γ f l
    exact (Simple.of_old (SetTree.Def.edge A (Γ:=Γ.old)
      (Term.const g.rel) l (Term.const j))).and (d (SetTree.node_def (Γ.old) g f l).expr)
  obtain ⟨y,p⟩ := SetTree.box g s
  refine ⟨y,fun z => (p _).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,⟨l,t⟩,rfl⟩
    exact ⟨SetTree.mem_node.mpr ⟨i,l,rfl⟩,t⟩
  rintro ⟨l,t⟩
  obtain ⟨i,a,rfl⟩ := SetTree.mem_elem.mp l
  exact ⟨i,⟨a,t⟩,rfl⟩

#print axioms Class.separate
#print axioms Class.induct
#print axioms exObj
end GapStudy.GapNext.Rich

