import ZThree.Survey

/-! All parts of the numerical survey test for a supplied family
are low, including both directions on the diagonal. -/
namespace GapStudy.ThreeSort.Local.Height
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {X : Type} {Γ : Ctx M X}
    {A : X → Height B} {f : X → M.F} {v x : X → M.R} {i j : X → M.N}

theorem byGraph_def (B : Alphabet M) (h : Term Γ.fam f)
    (p : Term Γ.num i) (q : Term Γ.real x) :
    Simple Γ (fun w => byGraph B (f w) (i w) (x w)) :=
  ((num p).numeral B.toGround).edge B.toGround (real q) h

theorem bit_def (B : Alphabet M) (h : Term Γ.real v)
    (p : Term Γ.num i) (q : Term Γ.num j) :
    Simple Γ (fun w => Bit B (v w) (i w) (j w)) :=
  ((num p).pair B.toGround (num q)).mem (real h)

theorem survey_def (a : Visible Γ A) (u : Term Γ.fam f) (k : Term Γ.real v) :
    Simple Γ (fun w => Survey (A w) (byGraph B (f w)) (v w)) := by
  let R := fun w => byGraph B (f w)
  have typed : Simple Γ (fun w => ∀ i x, R w i x → (A w).has x) := by
    refine allN ?_
    intro Y Δ π m i p
    refine allR ?_
    intro Z Θ ρ n x q
    let e := m.trans n
    exact (byGraph_def B (e.fam u) (n.num p) q).imp ((a.comp e).has q)
  have onto : Simple Γ (fun w => ∀ x, (A w).has x → ∃ i, R w i x) := by
    refine allR ?_
    intro Y Δ π m x p
    refine ((a.comp m).has p).imp (exN ?_)
    intro Z Θ ρ n i q
    exact byGraph_def B ((m.trans n).fam u) q (n.real p)
  have single : Simple Γ (fun w => ∀ i x y, R w i x → R w i y → x=y) := by
    refine allN ?_
    intro Y Δ π m i p
    refine allR ?_
    intro Z Θ ρ n x q
    refine allR ?_
    intro T Λ σ l y r
    have t := (m.trans (n.trans l)).fam u
    have j := (n.trans l).num p
    exact (byGraph_def B t j (l.real q)).imp
      ((byGraph_def B t j r).imp (Simple.eqR (l.real q) r))
  have diag : Simple Γ (fun w => ∀ i, Bit B (v w) i i ↔ ∃ x, R w i x) := by
    refine allN ?_
    intro Y Δ π m i p
    refine (bit_def B (m.real k) p p).iff (exR ?_)
    intro Z Θ ρ n x q
    exact byGraph_def B ((m.trans n).fam u) (n.num p) q
  have read : Simple Γ (fun w => ∀ i j x y, R w i x → R w j y →
      (Bit B (v w) i j ↔ (A w).lt x y ∨ x=y)) := by
    refine allN ?_
    intro Y Δ π m i p
    refine allN ?_
    intro Z Θ ρ n j q
    refine allR ?_
    intro T Λ σ l x r
    refine allR ?_
    intro W Φ η c y h
    let b := l.trans c
    let d := n.trans b
    let e := m.trans d
    have t := e.fam u
    have x' := c.real r
    exact (byGraph_def B t (d.num p) x').imp ((byGraph_def B t (b.num q) h).imp
      ((bit_def B (e.real k) (d.num p) (b.num q)).iff
        (((a.comp e).lt x' h).or (Simple.eqR x' h))))
  refine (typed.and (onto.and (single.and (diag.and read)))).congr ?_
  intro w
  constructor
  · rintro ⟨t,o,s,d,r⟩
    exact ⟨⟨fun p q => byGraph_def B (Term.const _) p q,fun _ _ => t _ _,o,
      fun _ _ _ => s _ _ _⟩,d,fun _ _ _ _ => r _ _ _ _⟩
  exact fun h => ⟨fun _ _ e => h.typed e,h.covers,fun _ _ _ e g => h.unique e g,h.diag,
    fun _ _ _ _ e g => h.read e g⟩

#print axioms survey_def
end GapStudy.ThreeSort.Local.Height
