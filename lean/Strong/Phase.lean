import Strong.Compare
import OneYTruth.Gap.GOneGridQuery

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
variable {I E J L y : B.R} {i j k n : B.N} {p q u v : Time G} {z : Item G} {F T : B.F} {r s : ℕ}
local instance ordNum : LinearOrder (Reduct.Num (V G)) := Canonical.numOrder (H G)


/-! Fit both internal syntax counters into the fixed countable
ordinal clock. The block number stays external. -/

abbrev band (G : Ground B) (p : Time G) := (ofLex (ofLex p).1).1
abbrev nth (G : Ground B) := Schedule.Blocks.digit (base G)
def placeAt (G : Ground B) (p : Time G) :=
  GOne.strip (GOne.strip (last (H G) (ofLex p).1) (ofLex (ofLex p).2).1)
    (ofLex (ofLex p).2).2

theorem place_strict (w : band G p=band G q) (e : p<q) :
    placeAt G p<placeAt G q := by
  rcases Prod.Lex.lt_iff.mp e with l|⟨l,r⟩
  · rcases Prod.Lex.lt_iff.mp l with b|⟨_,j,_,m⟩
    · exact (b.ne w).elim
    have g : last (H G) (ofLex p).1<last (H G) (ofLex q).1 := by
      obtain rfl : j=Fin.last 0 := by fin_cases j;rfl
      exact m
    exact GOne.strip_lt (.inl (GOne.strip_lt (.inl g)))
  unfold placeAt
  rw [l]
  rcases Prod.Lex.lt_iff.mp r with b|⟨a,b⟩
  · exact GOne.strip_lt (.inl (GOne.strip_lt (.inr ⟨rfl,b⟩)))
  exact GOne.strip_lt (.inr ⟨by rw [a],b⟩)

theorem place_unique (w : band G p=band G q) (e : placeAt G p=placeAt G q) : p=q := by
  rcases lt_trichotomy p q with l|rfl|l
  · exact ((place_strict w l).ne e).elim
  · rfl
  exact ((place_strict w.symm l).ne e.symm).elim

theorem band_low {p : X → Time G} (h : Vis G Γ p) (r : ℕ) :
    Simple Γ (fun x => band G (p x)=nth G r) :=
  lower (G:=G) ((BoundedDef.Def.eq h.lead (.const (nth G r).val)).congr fun _ =>
    ⟨Subtype.ext,congrArg Subtype.val⟩)

theorem place_low {p : X → Time G} {y : X → O (H G)}
    (h : Vis G Γ p) (a : VisibleO G Γ y) :
    Simple Γ (fun x => placeAt G (p x)=y x) := by
  let b := fun x => GOne.strip (last (H G) (ofLex (p x)).1) (ofLex (ofLex (p x)).2).1
  have s : Simple Γ (fun x => ∃ z : O (H G), b x=z ∧
      GOne.strip z (ofLex (ofLex (p x)).2).2=y x) := by
    refine exOrd ?_
    intro Y Δ π m z l
    have v := h.comp _ (visible_map G m)
    exact lower (G:=G) ((GOne.strip_small (H:=H G)
      (b:=fun u => last (H G) (ofLex (p (π u))).1)
      (m:=fun u => (ofLex (ofLex (p (π u))).2).1) (z:=z)
      (v.ords (Fin.last 0)) v.depth (known_term l)).and
      (GOne.strip_small (b:=z) (m:=fun u => (ofLex (ofLex (p (π u))).2).2) (z:=y ∘ π)
        (known_term l) v.slot (known_term (ord_comp a m))))
  exact s.congr fun _ => ⟨by rintro ⟨_,rfl,h⟩;exact h,fun h => ⟨_,rfl,h⟩⟩

#print axioms place_low
#print axioms place_strict

end
end GapStudy.GapNext.Rich
