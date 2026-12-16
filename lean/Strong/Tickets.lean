import Strong.Theory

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
variable {I E J L y : B.R} {i j k n : B.N} {p q u v : O (H G)} {f g : Item G}


/-! A low, many-one naming convention for the fixed clock. For an
arbitrary head relation choose the first index of each value and
the first ordinal value at each index. This makes both uniqueness
claims independent of the presentation of the relation. -/

theorem allOrd {P : X → O (H G) → Prop}
    (d : ∀ {Y : Type} {Δ : Ctx B Y} (π : Y → X), Map Δ Γ π → ∀ i, VisibleO G Δ i →
      Simple Δ (fun y => P (π y) (i y))) : Simple Γ (fun x => ∀ i, P x i) :=
  (exOrd (P:=fun x i => ¬P x i) (fun π m i k => (d π m i k).neg)).neg.congr fun _ => by simp

theorem least_old {R : O (H G) → Prop}
    (d : ∀ {X : Type} {Γ : Ctx B X} (i : X → O (H G)), VisibleO G Γ i →
      Simple Γ (fun x => R (i x))) (h : ∃ i, R i) : ∃ i, R i ∧ ∀ j, j < i → ¬R j := by
  let P (x : Item G) := ∃ i, obj (H G) i=x ∧ R i
  have e : ∀ {Y : Type} {Γ : Ctx B Y} (f : Y → Item G), Known G Γ f → Simple Γ (P ∘ f) := by
    intro Y Γ f u
    refine exOrd (G:=G) ?_
    intro Z Θ π m i k
    exact (equal k (carry u m)).and (d i k)
  obtain ⟨z,t⟩ := to_bound e
  have b : BoundedDef.Def (V G) {HullTriangle.mark} R := by
    have u : BoundedDef.Term {HullTriangle.mark (H:=H G)} HullTriangle.mark := .inl rfl
    refine (BoundedDef.Def.mem (V:=V G) u (.const z)).congr ?_
    intro i
    exact (t (obj _ i)).trans ⟨fun ⟨_,r,h⟩ => obj_inj _ r ▸ h,fun h => ⟨_,rfl,h⟩⟩
  exact HullTriangle.least_ord b h

def Ticket (G : Local.Ground B) (f : Item G) (i : B.N) (x : O (H G)) :=
  Graph.Entry (V G) f.val ((copy G).e i).val (digit (H G) x) ∧
  (∀ j, Mem (V G) j ((copy G).e i).val → ¬Graph.Entry (V G) f.val j (digit (H G) x)) ∧
  ∀ y, Mem (V G) y (digit (H G) x) → ¬Graph.Entry (V G) f.val ((copy G).e i).val y

theorem Ticket.unique (a : Ticket G f i p) (b : Ticket G f j p) : i=j := by
  letI := Canonical.numOrder (H G)
  apply (copy G).e.injective
  exact le_antisymm (le_of_not_gt fun m => a.2.1 _ m b.1)
    (le_of_not_gt fun m => b.2.1 _ m a.1)

theorem Ticket.single (a : Ticket G f i p) (b : Ticket G f i q) : p=q :=
  le_antisymm (le_of_not_gt fun m => a.2.2 _ m b.1) (le_of_not_gt fun m => b.2.2 _ m a.1)

theorem Listing.ticket {d : Limit (H G)} {L : Listing G d} (a : L.First i p) :
    Ticket G L.f i p := by
  refine ⟨a.1,a.2,?_⟩
  intro y u t
  have l : Mem (V G) y (H G).height := (H G).height_ord.1 _ p.property y u
  let z : O (H G) := ⟨⟨y,.inl l⟩,l⟩
  have v := Image.entry_part (H G) L.f (OldInduction.old (H G) ((copy G).e i))
  have e := obj_inj (H G) (L.surj.1.single ((v (obj _ p)).mpr a.1) ((v (obj _ z)).mpr t))
  exact (show z<p from u).ne e.symm

theorem ticket_low {f : X → Item G} {i : X → B.N} {p : X → O (H G)}
    (u : Known G Γ f) (t : Term Γ.num i) (w : VisibleO G Γ p) :
    Simple Γ (fun x => Ticket G (f x) (i x) (p x)) := by
  have m := known_term (visible_num G t)
  have a := known_term u
  have b := known_term w
  exact lower (G:=G) ((BoundedDef.Def.entry a m b).and
    ((PacketTower.forall_mem m (BoundedDef.Def.entry (a.fst id) (.snd _ id) (b.fst id)).neg).and
     (PacketTower.forall_mem b (BoundedDef.Def.entry (a.fst id) (m.fst id) (.snd _ id)).neg)))

#print axioms least_old
#print axioms ticket_low

end
end GapStudy.GapNext.Rich

