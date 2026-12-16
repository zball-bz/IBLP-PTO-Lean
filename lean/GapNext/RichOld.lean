import GapNext.RichGround

/-! Converting an arbitrary bounded ambient test into an actual low formula,
and collecting the trace of a low old-object predicate as an ambient class. -/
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

abbrev base (G : Local.Ground B) : OldDef.Base := ⟨_,V G,H G⟩
abbrev Item (G : Local.Ground B) := Old (V G)
def image (G : Local.Ground B) (x : Item G) : SetTree.Obj G.ar := (copy G).j x

theorem copy_image (x : Item G) : image G x = (((oldClass G).copy (oldClass G).height).symm x).val :=
  copy_proj G x

abbrev Known (G : Local.Ground B) (Γ : Ctx B X) (f : X → Item G) :=
  Rich.Object Γ (image G ∘ f)

variable {f g : X → Item G}

theorem inl (v : Item G) : v.val = Sum.inl (image G v) := by
  rw [copy_image]
  exact (congrArg Subtype.val (((oldClass G).copy (oldClass G).height).apply_symm_apply v)).symm

theorem carry (a : Known G Γ f) (m : Map Δ Γ π) : Known G Δ (f ∘ π) := a.comp (map_old m)

theorem literal (v : Item G) : Known G Γ (fun _ => v) := SetTree.Expr.const _ _

theorem recognized (a : Known G Γ f) : Tower.Known Γ (fun x => (f x).val) :=
  .inl ⟨_,a,funext fun _ => inl _⟩

theorem equal (a : Known G Γ f) (b : Known G Γ g) : Simple Γ (fun x => f x=g x) :=
  (Simple.of_old (a.eq b)).congr fun _ => (copy G).injective.eq_iff

theorem belongs (a : Known G Γ f) (b : Known G Γ g) :
    Simple Γ (fun x => Mem (part (V G)) (f x) (g x)) :=
  (Simple.of_old (a.mem b)).congr fun _ => (copy G).faithful _ _

theorem exOld {P : X → Item G → Prop} (d : ∀ {Y : Type} {Δ : Ctx B Y}
    (π : Y → X), Map Δ Γ π → ∀ z, Known G Δ z → Simple Δ (fun y => P (π y) (z y))) :
    Simple Γ (fun x => ∃ z, P x z) := by
  have e : Simple Γ (fun x => ∃ z : SetTree.Obj G.ar,
      ∃ h : (oldClass G).M z, P x ((oldClass G).copy _ ⟨z,h⟩)) := by
    refine exObj ?_
    intro Y Δ π m z k
    let T := fun y => (oldClass G).M (z y)
    let v := fun y : Subtype T => (oldClass G).copy (oldClass G).height ⟨z y.val,y.property⟩
    refine guard ((oldClass G).formula k) (d _ (m.trans (sub Δ T)) v ?_)
    have u : image G ∘ v = z ∘ Subtype.val := by
      funext y
      simp only [v,comp_apply,copy_image,Equiv.symm_apply_apply]
    unfold Known
    exact u.symm ▸ k.comp (map_old (sub Δ T))
  refine e.congr fun x => ⟨fun ⟨_,_,p⟩ => ⟨_,p⟩,?_⟩
  rintro ⟨v,l⟩
  obtain ⟨⟨w,a⟩,rfl⟩ := ((oldClass G).copy (oldClass G).height).surjective v
  exact ⟨w,a,l⟩

theorem allOld {P : X → Item G → Prop} (d : ∀ {Y : Type} {Δ : Ctx B Y}
    (π : Y → X), Map Δ Γ π → ∀ z, Known G Δ z → Simple Δ (fun y => P (π y) (z y))) :
    Simple Γ (fun x => ∀ z, P x z) :=
  (exOld (P:=fun x z => ¬P x z) (fun π m z k => (d π m z k).neg)).neg.congr fun _ => by simp

theorem from_bound {Ω : Set (X → Tower.U B G.ar)}
    (k : ∀ f ∈ Ω, Tower.Known Γ f) (d : BoundedDef.Def (V G) Ω P) : Simple Γ P := by
  obtain ⟨p,m,e,a,t⟩ := d
  have l (i) : Tower.Known Γ (e i) := by
    rcases a i with s | ⟨v,r⟩
    · exact k _ s
    rw [show e i = (fun _ => v) from funext r]
    exact Tower.Known.const _ _
  exact (Tower.matrix (oldClass G).carrier (oldClass G).height m (σ:=fun x i => e i x)
    (fun _ _ => False) l).congr t

theorem to_bound {P : Item G → Prop}
    (a : ∀ {X : Type} {Γ : Ctx B X} (f : X → Item G), Known G Γ f → Simple Γ (P ∘ f)) :
    ∃ z, ∀ x : Item G, Mem (V G) x.val z ↔ P x := by
  let Q := fun z : SetTree.Obj G.ar => ∃ x, image G x=z ∧ P x
  have d : Class Q := by
    intro X Γ f v
    refine exOld ?_
    intro Y Δ π m x s
    exact (Simple.of_old (s.eq (v.comp (map_old m)))).and (a x s)
  obtain ⟨z,h⟩ := Tower.classObj d
  refine ⟨z,fun x => ?_⟩
  rw [inl x]
  refine (h (.inl (image G x))).trans ?_
  constructor
  · rintro ⟨_,⟨u,rfl,t⟩,e⟩
    exact ((copy G).injective (Sum.inl.inj e)).symm ▸ t
  intro v
  exact ⟨_,⟨x,rfl,v⟩,rfl⟩

#print axioms exOld
#print axioms from_bound
#print axioms to_bound
end
end GapStudy.GapNext.Rich

