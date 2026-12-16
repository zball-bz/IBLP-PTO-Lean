import GapNext.RichEquations

/-! One application of weak recursion constructs an entire window of the
schedule. Its mask enforces zero off the window. Distinct windows need not be chosen coherently. -/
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

theorem solution (w : Weak.Scheme G) (L : Listing G b) :
    ∃ R : Rel G, Clips.Solution (B:=base G) b R := by
  obtain ⟨I,E,d,t,c⟩ := L.clock
  obtain ⟨F,v⟩ := w.solve c L.step
  refine ⟨L.Cells F,collect (G:=G) (R:=L.Cells F) (fun a e =>
    L.cells_low (Term.const F) a e),?_,?_,?_⟩
  · intro p z l
    exact L.cells_early l
  · letI := Canonical.numOrder (H G)
    intro p z l
    obtain ⟨i,h⟩ := L.covers (p:=p) l
    obtain ⟨T,u,a⟩ := v i ((d _).mpr ⟨_,h⟩)
    have e := L.equation F i p h T a z
    rw [restrict_eq d t h u] at e
    exact e
  rintro p z (h|⟨_,_,h,_⟩)
  · exact .inl h.1
  exact Clips.valid_inside (B:=base G) h.1
end Listing

theorem schedules (w : Weak.Scheme G) (a : SetTree.Build.Relative.Tall G.ar) :
    Weak.BoundedSchedules (ground G a) := by
  intro b
  obtain ⟨L⟩ := listing G a b
  exact Listing.solution w L

theorem tall_placement (w : Weak.Scheme G) (a : SetTree.Build.Relative.Tall G.ar) :
    Weak.OpenPlacement B := Weak.glue (ground G a) (schedules w a) (placed G)

theorem all_placements (w : Weak.Scheme G) : Weak.OpenPlacement B := by
  rcases SetTree.Build.Relative.dichotomy G.ar with h|⟨a,h⟩
  · exact tall_placement w h
  exact Weak.boundedPlacement G h

#print axioms Listing.solution
#print axioms schedules
#print axioms tall_placement
#print axioms all_placements
end
end GapStudy.GapNext.Rich

