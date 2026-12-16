import ZThree.Unbounded

/-! Low tests for comparisons of candidate arbitrary family codes. -/
namespace GapStudy.ThreeSort.Local.Height
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {r : ℕ}
    {X : Type} {Γ : Ctx M X} {p q d e g : X → M.F}
    {x : X → M.R}

def codedMaps (B : Alphabet M) (p d q e g : M.F) :=
  Aligned B p d q e g ∧ ∀ i, M.upper i p → ∃ j, B.edge g i j

def codedMiss (B : Alphabet M) (q g : M.F) :=
  ∃ j, M.upper j q ∧ ∀ i, ¬B.edge g i j

def codedLT (B : Alphabet M) (p d q e : M.F) :=
  ∃ g, codedMaps B p d q e g ∧ codedMiss B q g

def codedPoint (B : Alphabet M) (p d q e : M.F) (i : M.R) :=
  M.upper i q ∧ ∃ g, codedMaps B p d q e g ∧
    ∀ j, M.upper j q → (B.edge e j i ↔ ∃ u, B.edge g u j)

theorem codedMaps_def (B : Alphabet M) (a : Term Γ.fam p) (b : Term Γ.fam d)
    (c : Term Γ.fam q) (h : Term Γ.fam e) (v : Term Γ.fam g) :
    Simple Γ (fun x => codedMaps B (p x) (d x) (q x) (e x) (g x)) := by
  refine (aligned_def B a b c h v).and (allR ?_)
  intro Y Δ π m i s
  refine (Simple.elem s (m.fam a)).imp (exR ?_)
  intro Z Θ ρ n j t
  exact B.edge_def ((m.trans n).fam v) (n.real s) t

theorem codedLT_def (B : Alphabet M) (a : Term Γ.fam p) (b : Term Γ.fam d)
    (c : Term Γ.fam q) (h : Term Γ.fam e) :
    Exist 1 Γ (fun x => codedLT B (p x) (d x) (q x) (e x)) := by
  refine exF ?_
  intro Y Δ π m f v
  refine Simple.toDef ((codedMaps_def B (m.fam a) (m.fam b) (m.fam c) (m.fam h) v).and (exR ?_)) _ _
  intro Z Θ ρ n j k
  refine (Simple.elem k ((m.trans n).fam c)).and (allR ?_)
  intro U Ξ σ l i u
  exact (B.edge_def ((n.trans l).fam v) u (l.real k)).neg

theorem codedPoint_def (B : Alphabet M) (a : Term Γ.fam p) (b : Term Γ.fam d)
    (c : Term Γ.fam q) (h : Term Γ.fam e) (l : Term Γ.real x) :
    Exist 1 Γ (fun j => codedPoint B (p j) (d j) (q j) (e j) (x j)) := by
  refine ((Simple.elem l c).toDef _ _).and (exF ?_)
  intro Y Δ π m f v
  refine Simple.toDef ((codedMaps_def B (m.fam a) (m.fam b) (m.fam c) (m.fam h) v).and (allR ?_)) _ _
  intro Z Θ ρ n j k
  let t := m.trans n
  refine (Simple.elem k (t.fam c)).imp
    ((B.edge_def (t.fam h) k (t.real l)).iff (exR ?_))
  intro U Ξ σ s i u
  exact B.edge_def ((n.trans s).fam v) u (s.real k)

theorem codedLT_iff (A D : Height B) :
    codedLT B A.carrier A.rel D.carrier D.rel ↔ Lt A D := (lt_iff_miss A D).symm

theorem codedPoint_iff (A D : Height B) (i : M.R) :
    codedPoint B A.carrier A.rel D.carrier D.rel i ↔ D.has i ∧ Eqv A (D.cut i) :=
  and_congr_right fun h => (ident_cut _ _ _ h).symm

/-- Different certificates for one input need only agree as
internally presented types. No canonical choice of codes is postulated. -/
structure Names (B : Alphabet M) (r : ℕ) (K : M.R → M.F → M.F → Prop) : Prop where
  test : ∀ {X : Type} {Γ : Ctx M X} {x p d}, Term Γ.real x → Term Γ.fam p → Term Γ.fam d →
    Exist (r+1) Γ (fun z => K (x z) (p z) (d z))
  legit : ∀ {x p d}, K x p d → Eligible B p d
  supported : ∀ {x p d}, K x p d → B.C x
  single : ∀ {x A D}, K x (A : Height B).carrier A.rel → K x (D : Height B).carrier D.rel → Eqv A D

namespace Names
variable {K : M.R → M.F → M.F → Prop}

def active (K : M.R → M.F → M.F → Prop) (x : M.R) := ∃ p d, K x p d

theorem active_def (n : Names B r K) (a : Term Γ.real x) :
    Exist (r+1) Γ (fun z => active K (x z)) := by
  refine exF ?_
  intro Y Δ π m p b
  refine exF ?_
  intro Z Θ ρ v d c
  exact n.test ((m.trans v).real a) (v.fam b) c

def Less (B : Alphabet M) (K : M.R → M.F → M.F → Prop) (x y : M.R) :=
  ∃ p d q e, K x p d ∧ K y q e ∧ codedLT B p d q e

theorem less_def (n : Names B r K) : BinaryAt (M:=M) false (r+1) (Less B K) := by
  intro X Γ x y a b
  refine exF ?_
  intro Y Δ π m p s
  refine exF ?_
  intro Z Θ ρ v d t
  refine exF ?_
  intro U Ξ σ u q l
  refine exF ?_
  intro S Λ τ k e h
  let w := u.trans k
  let f := v.trans w
  let g := m.trans f
  exact (n.test (g.real a) (f.fam s) (w.fam t)).and
    ((n.test (g.real b) (k.fam l) h).and
      ((codedLT_def B (f.fam s) (w.fam t) (k.fam l) h).weaken (by omega)))

def AtPoint (D : Height B) (K : M.R → M.F → M.F → Prop) (x i : M.R) :=
  ∃ p d, K x p d ∧ codedPoint B p d D.carrier D.rel i

theorem atPoint_def (n : Names B r K) (D : Height B) :
    BinaryAt (M:=M) false (r+1) (AtPoint D K) := by
  intro X Γ x y a b
  refine exF ?_
  intro Y Δ π m p s
  refine exF ?_
  intro Z Θ ρ v d t
  exact (n.test ((m.trans v).real a) (v.fam s) t).and
    ((codedPoint_def B (v.fam s) t (Term.const _) (Term.const _) ((m.trans v).real b)).weaken
      (by omega))

#print axioms active_def
#print axioms less_def
#print axioms atPoint_def
end Names
end GapStudy.ThreeSort.Local.Height
