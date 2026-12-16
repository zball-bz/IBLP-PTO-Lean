import GapNext.RichQuestion

/-! The actual family restriction coincides with strict temporal precedence.
Duplicates among real presentations are handled by uniqueness of the decoded payload. -/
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

variable {z : Item G} {F T : B.F} {I E : B.R}

theorem before_old (h : Active b p) (s : early q z) :
    letI := Canonical.numOrder (H G)
    q < p := by
  letI := Canonical.numOrder (H G)
  apply Prod.Lex.lt_iff.mpr
  left
  apply Prod.Lex.lt_iff.mpr
  left
  have a : (ofLex (ofLex q).1).1 = zNum (H G) := s.1
  rw [a,h.1]
  exact bump_gt _ _

theorem no_early (h : Active b p) (z : Item G) : ¬early p z := by
  intro s
  letI := Canonical.numOrder (H G)
  exact (lt_irrefl p) (before_old h s)

theorem cells_early (e : Schedule.Blocks.lead (B:=base G) p=zNum (H G)) :
    L.Cells F p z ↔ early p z := by
  apply or_iff_left
  rintro ⟨_,_,t,_⟩
  have a := e.symm.trans t.1.1
  exact (Schedule.zero_ne_one (base G)) a

theorem restrict_eq {L : Listing G b} (r : ∀ i, B.lower i I ↔ L.Domain i)
    (w : ∀ i j, Weak.Before G E i j ↔ L.Edge i j) (a : L.Numbered i p)
    (s : Weak.Restricts G I E F i T) :
    letI := Canonical.numOrder (H G)
    L.Cells T = OmegaY.PTO.Gap.Uniform.prev (L.Cells F) p := by
  letI := Canonical.numOrder (H G)
  funext q z
  apply propext
  constructor
  · rintro (u|⟨j,x,jq,xz,h⟩)
    · exact ⟨before_old a.1 u,.inl u⟩
    obtain ⟨f,_,l⟩ := s.entry.mp h
    exact ⟨(L.below jq a).mp ((w _ _).mp l),.inr ⟨j,x,jq,xz,f⟩⟩
  rintro ⟨l,u|⟨j,x,jq,xz,f⟩⟩
  · exact .inl u
  exact .inr ⟨j,x,jq,xz,s.entry.mpr ⟨f,(r j).mpr ⟨_,jq⟩,(w _ _).mpr ((L.below jq a).mpr l)⟩⟩

theorem equation (F : B.F) (i : B.N) (p : Time G) (a : L.Numbered i p)
    (T : B.F) (v : ∀ x, Weak.Bit G F i x ↔ L.Question T i x) (z : Item G) :
    L.Cells F p z ↔ process 0 (base G) p z (L.Cells T) := by
  constructor
  · rintro (u|⟨j,x,t,k,h⟩)
    · exact (no_early a.1 _ u).elim
    obtain rfl := a.unique t
    obtain ⟨q,y,r,s,w⟩ := (v _).mp h
    obtain rfl := a.single r
    obtain rfl := k.single s
    exact w
  intro h
  obtain ⟨x,l⟩ := payload z
  exact .inr ⟨i,x,a,l,(v _).mpr ⟨p,z,a,l,h⟩⟩

#print axioms restrict_eq
#print axioms equation
end Listing
end
end GapStudy.GapNext.Rich

