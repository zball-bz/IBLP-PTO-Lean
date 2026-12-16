import GapNext.RichTime

/-! The order and its domain are actual reals of the original Henkin structure.
The minimum argument uses the admitted subset as a parameter. -/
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

def Domain (n : B.N) := ∃ p, L.Numbered n p
def Edge (i j : B.N) :=
  letI := Canonical.numOrder (H G)
  ∃ p q, L.Numbered i p ∧ L.Numbered j q ∧ p < q

theorem domain (L : Listing G b) : ∃ I : B.R, ∀ i, B.lower i I ↔ L.Domain i := by
  refine Simple.realizeN G.low ?_
  refine quantTime (G:=G) ?_
  intro Y Δ π m i t
  exact L.numbered_low (m.num (numId B)) t

theorem edge (L : Listing G b) :
    ∃ E : B.R, ∀ i j, Weak.Before G E i j ↔ L.Edge i j := by
  have d : ∀ {X : Type} {Γ : Ctx B X} {i j : X → B.N}, Term Γ.num i → Term Γ.num j →
      Simple Γ (fun x => L.Edge (i x) (j x)) := by
    intro X Γ i j u v
    refine quantTime (G:=G) ?_
    intro Y Δ π m p s
    refine quantTime (G:=G) ?_
    intro Z Θ ρ k q h
    have a := s.comp ρ (visible_map G k)
    exact (L.numbered_low ((m.trans k).num u) a).and
      ((L.numbered_low ((m.trans k).num v) h).and (lt_time a h))
  obtain ⟨E,f⟩ := G.of_bits (P:=L.Edge) d
  exact ⟨E,fun i j => (G.col_mem E i j).symm.trans (f i j)⟩

theorem below (a : L.Numbered i p) (d : L.Numbered j q) :
    letI := Canonical.numOrder (H G)
    L.Edge i j ↔ p < q := by
  letI := Canonical.numOrder (H G)
  constructor
  · rintro ⟨p',q',u,v,h⟩
    rw [a.single u,d.single v]
    exact h
  exact fun l => ⟨_,_,a,d,l⟩

theorem minimum (Z : B.R) (m : ∃ i, L.Domain i ∧ B.lower i Z) :
    ∃ i, L.Domain i ∧ B.lower i Z ∧ ∀ j, L.Domain j → L.Edge j i → ¬ B.lower j Z := by
  letI := Canonical.numOrder (H G)
  let T := fun p => ∃ i, L.Numbered i p ∧ B.lower i Z
  have d : Rich.Uniform G (fun p _ => T p) := by
    intro X Γ p z s _
    refine Local.exN ?_
    intro Y Δ π m i t
    exact (L.numbered_low t (s.comp π (visible_map G m))).and (Simple.mem t (Term.const _))
  have e : ReadsPhase (H G) (X:=Unit) (k:=0) ∅ (fun _ p _ => T p) := collect (G:=G) (R:=fun p _ => T p) d
  obtain ⟨i,⟨p,a⟩,u⟩ := m
  obtain ⟨q,⟨n,t,w⟩,l⟩ := Windowed.minimum_phase (H:=H G) (R:=T)
    (fun i h => e (fun _ => ()) (fun _ r => False.elim r) (i:=i)
      (z:=fun _ => NatPlus.wObj (H G)) h (.const _)) ⟨p,i,a,u⟩
  refine ⟨n,⟨_,t⟩,w,?_⟩
  rintro j ⟨p,c⟩ r h
  exact l _ ((L.below c t).mp r) ⟨_,c,h⟩

theorem clock : ∃ I E, (∀ i, B.lower i I ↔ L.Domain i) ∧
    (∀ i j, Weak.Before G E i j ↔ L.Edge i j) ∧ Weak.Clock G I E := by
  letI := Canonical.numOrder (H G)
  obtain ⟨I,r⟩ := L.domain
  obtain ⟨E,t⟩ := L.edge
  refine ⟨I,E,r,t,?_⟩
  unfold Weak.Clock
  simp only [r,t]
  refine ⟨?_,?_,?_,L.minimum⟩
  · rintro i ⟨p,a⟩ l
    exact (lt_irrefl p) ((L.below a a).mp l)
  · rintro i j k ⟨p,a⟩ ⟨q,b⟩ ⟨r,c⟩ x y
    exact (L.below a c).mpr (((L.below a b).mp x).trans ((L.below b c).mp y))
  rintro i j ⟨p,h⟩ ⟨q,l⟩
  rcases lt_trichotomy p q with x|x|x
  · exact .inl ((L.below h l).mpr x)
  · exact .inr (.inl (h.unique (x.symm ▸ l)))
  exact .inr (.inr ((L.below l h).mpr x))

#print axioms clock
#print axioms minimum
end Listing
end
end GapStudy.GapNext.Rich

