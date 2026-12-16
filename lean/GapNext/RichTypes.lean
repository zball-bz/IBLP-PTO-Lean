import GapNext.RichOld

/-! Uniform parameters of the old head, including every internal number and ordinal,
can be read with number and real quantification alone. -/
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

abbrev VisibleN (G : Local.Ground B) (Γ : Ctx B X) (n : X → Reduct.Num (V G)) :=
  Known G Γ (OldInduction.old (H G) ∘ n)
abbrev VisibleO (G : Local.Ground B) (Γ : Ctx B X) (u : X → O (H G)) :=
  Known G Γ (obj (H G) ∘ u)
def available (G : Local.Ground B) (Γ : Ctx B X) :=
  {f : X → Tower.U B G.ar | Tower.Known Γ f}

theorem lower (d : BoundedDef.Def (V G) (available G Γ) P) : Simple Γ P :=
  from_bound (fun _ t => t) d

theorem known_term {f : X → Item G} (a : Known G Γ f) :
    BoundedDef.Term (available G Γ) (fun x => (f x).val) := .inl (recognized a)

theorem visible_num {i : X → B.N} (G : Local.Ground B) (a : Term Γ.num i) :
    VisibleN G Γ ((copy G).e ∘ i) := by
  have e : image G ∘ OldInduction.old (H G) ∘ (copy G).e ∘ i = SetTree.num G.ar ∘ i :=
    funext fun _ => (copy G).num _
  unfold VisibleN Known
  rw [e]
  exact (SetTree.Expr.num (Γ:=Γ.old) G.ar a)

theorem exNum {P : X → Reduct.Num (V G) → Prop} (d : ∀ {Y : Type} {Δ : Ctx B Y}
    (π : Y → X), Map Δ Γ π → ∀ n, VisibleN G Δ n → Simple Δ (fun y => P (π y) (n y))) :
    Simple Γ (fun x => ∃ n, P x n) := by
  refine (Local.exN (R:=fun x i => P x ((copy G).e i)) ?_).congr fun _ =>
    (copy G).e.surjective.exists.symm
  intro Y Δ π m i l
  exact d π m _ (visible_num G l)

theorem exOrd {P : X → O (H G) → Prop} (d : ∀ {Y : Type} {Δ : Ctx B Y}
    (π : Y → X), Map Δ Γ π → ∀ i, VisibleO G Δ i → Simple Δ (fun y => P (π y) (i y))) :
    Simple Γ (fun x => ∃ i, P x i) := by
  have t : Simple Γ (fun x => ∃ y : Item G,
      ∃ h : Mem (V G) y.val (H G).height, P x (asOrd (H G) y (((H G).height_iff y).mp h))) := by
    refine exOld ?_
    intro Y Δ π m f a
    let T (y) := Mem (V G) (f y).val (H G).height
    have v : Simple Δ T := Tower.Known.mem (recognized a) (.const _ _)
    let u : Subtype T → O (H G) := fun y =>
      asOrd (H G) _ (((H G).height_iff (f y.val)).mp y.property)
    exact guard v (d _ (m.trans (sub Δ T)) u (carry (f:=f) (π:=Subtype.val) a (sub Δ T)))
  refine t.congr fun x => ⟨fun ⟨_,_,h⟩ => ⟨_,h⟩,?_⟩
  rintro ⟨i,r⟩
  exact ⟨obj (H G) i,i.property,r⟩

theorem pair_visible {u v : X → Item G} (a : Known G Γ u) (b : Known G Γ v) :
    Known G Γ (fun x => NameCode.pair (H G) (u x) (v x)) := by
  have e : image G ∘ (fun x => NameCode.pair (H G) (u x) (v x)) =
      fun x => SetTree.pair (image G (u x)) (image G (v x)) :=
    funext fun _ => (copy G).pair (NameCode.pair_spec _ _ _)
  unfold Known
  rw [e]
  exact a.pair b

theorem pair_test {u v w : X → Item G} (a : Known G Γ u) (b : Known G Γ v) (c : Known G Γ w) :
    Simple Γ (fun x => NameCode.pair (H G) (u x) (v x)=w x) := equal (pair_visible a b) c

#print axioms exNum
#print axioms exOrd
#print axioms pair_test
end
end GapStudy.GapNext.Rich

