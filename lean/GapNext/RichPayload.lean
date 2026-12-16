import GapNext.RichOrder

/-! A real codes a pointed internally well-founded graph. The code may vary for
the same object. The decoded object, when it exists, is unique. -/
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

def Payload (G : Local.Ground B) (x : B.R) (z : Item G) :=
  ∃ (r : B.R) (i : B.N), ∃ h : Induct (Arithmetic.Reals B) (SetTree.Edge G.ar (oldReal B r)),
    Weak.address G i r = x ∧ SetTree.node ⟨oldReal B r,h⟩ i = image G z

theorem payload (z : Item G) : ∃ x, Payload G x z := by
  obtain ⟨⟨⟨r,h⟩,i⟩,e⟩ := SetTree.points (image G z)
  obtain ⟨r,rfl⟩ := (oldReal_faithful B).2 r
  exact ⟨_,r,i,h,rfl,e⟩

theorem Payload.single {x : B.R} {u v : Item G} (a : Payload G x u) (b : Payload G x v) :
    u=v := by
  obtain ⟨r,i,h,rfl,l⟩ := a
  obtain ⟨s,j,k,e,t⟩ := b
  obtain ⟨rfl,rfl⟩ := Weak.inject G e
  exact (copy G).injective (l.symm.trans t)

theorem payload_low {x : X → B.R} {z : X → Item G} (u : Term Γ.real x) (t : Known G Γ z) :
    Simple Γ (fun w => Payload G (x w) (z w)) := by
  refine Local.exR ?_
  intro Y Δ π m r l
  refine Local.exN ?_
  intro Z Θ ρ n i k
  let T (w : Z) := Induct (Arithmetic.Reals B) (SetTree.Edge G.ar (oldReal B (r (ρ w))))
  let q (w : Subtype T) : SetTree.Point G.ar := ⟨⟨oldReal B (r (ρ w.val)),w.property⟩,i w.val⟩
  have v : SetTree.Visible (restrict Θ T).old q :=
    ⟨old_of_term (Γ:=restrict Θ T) ((n.real l).sub T),k.sub T⟩
  have s : Simple Θ T := Simple.of_old (SetTree.Def.induct G.ar (old_of_term (n.real l)))
  have w := (((Local.num k).numeral G).pair G (Local.real (n.real l))).eq
    (Local.real ((m.trans n).real u))
  exact guard s (Simple.and (w.comp (sub Θ T)) (Simple.of_old (v.expr.eq
    (carry t ((m.trans n).trans (sub Θ T))))))

theorem bit_low (G : Local.Ground B) {f : X → B.F} {i : X → B.N} {x : X → B.R}
    (v : Term Γ.fam f) (m : Term Γ.num i) (t : Term Γ.real x) :
    Simple Γ (fun w => Weak.Bit G (f w) (i w) (x w)) :=
  (((Local.num m).numeral G).pair G (Local.real t)).elem v

#print axioms payload
#print axioms Payload.single
#print axioms payload_low
end
end GapStudy.GapNext.Rich

