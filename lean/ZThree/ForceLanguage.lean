import ZThree.Assertion

/-! A concrete formula interface for the simultaneous decision
lemma. Extra binary symbols may include any supplied relation
tables. In particular constant predicates need not be definable in
the small hull. They are read there by their restricted values.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} {W : Scope D}
    {P a μ : Obj D} {X : Type} {τ : Input D X}
    {σ : X → ℕ → Obj D}

inductive Query
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | order (i j : ℕ)
  | relation (n i j : ℕ)
  | neg (p : Query)
  | and (p q : Query)
  | ex (i : ℕ) (p : Query)

abbrev Symbols (D : Basis M) := ℕ → Obj D → Obj D → Obj D → Prop

namespace Query
def Force (P a : Obj D) (L : Symbols D) (σ : ℕ → Obj D) (p : Obj D) : Query → Prop
  | .eq i j => σ i=σ j
  | .mem i j => Obj.mem (σ i) (σ j)
  | .order i j => before (σ i) (σ j)
  | .relation n i j => L n (σ i) (σ j) p
  | .neg t => Deny P (fun q => Force P a L σ q t) p
  | .and t u => Force P a L σ p t ∧ Force P a L σ p u
  | .ex i t => Positive P
      (fun q => ∃ y, Obj.mem y a ∧ Force P a L (update σ i y) q t) p

def Sat (a : Obj D) (L : Symbols D) (σ : ℕ → Obj D) (p : Obj D) : Query → Prop
  | .eq i j => σ i=σ j
  | .mem i j => Obj.mem (σ i) (σ j)
  | .order i j => before (σ i) (σ j)
  | .relation n i j => L n (σ i) (σ j) p
  | .neg t => ¬Sat a L σ p t
  | .and t u => Sat a L σ p t ∧ Sat a L σ p u
  | .ex i t => ∃ y, Obj.mem y a ∧ Sat a L (update σ i y) p t

end Query

variable [Adequate D]
structure Tables (W : Scope D) (P : Obj D) (L : Symbols D) : Prop where
  test : ∀ n, LocalTriple W (L n)
  stable : ∀ n i j, Regular P (L n i j)

theorem assertion {L : Symbols D} (s : Setting W a μ) (u : W.has P) (v : Sub P a)
    (k : Track W a τ) (l : Marked W τ σ) (t : Tables W P L) (p : Query) :
    Assertion W a μ P τ (fun x q => Query.Force P a L (σ x) q p)
      (fun b x q => Query.Sat b L (σ x) q p) := by
  induction p generalizing X with
  | eq i j => exact Assertion.constant s (Plain.eq (l i) (l j)) P
  | mem i j => exact Assertion.constant s (Plain.mem (l i) (l j)) P
  | order i j => exact Assertion.constant s (Plain.before (l i) (l j)) P
  | relation n i j =>
    exact Assertion.atom (F:=fun x q => L n (σ x i) (σ x j) q) s u v k
      (t.test n (l i).fst (l j).fst (Mark.snd _ _)) (fun _ _ => t.stable _ _ _)
  | and _ _ ih jh => exact (ih k l).and s (jh k l)
  | neg _ ih => exact (ih k l).neg u
  | ex i _ ih => exact (ih (k.up s) (l.bind i)).ex s u v k

theorem decide_formulas {L : Symbols D} (s : Setting W a μ) (u : W.has P) (v : Sub P a)
    (k : Track W a τ) (l : Marked W τ σ) (t : Tables W P L) (ps : List Query) :
    Achievable W a μ P (fun b p => ∀ φ ∈ ps, ∀ x, WithinSet b τ x → ∀ q,
      Stronger P p q → ∀ r, Stronger P q r →
        (Query.Force P a L (σ x) r φ ↔ Query.Sat b L (σ x) q φ)) :=
  Achievable.all_list s (fun φ => SettlesOn P τ (fun x q => Query.Force P a L (σ x) q φ)
    (fun b x q => Query.Sat b L (σ x) q φ)) ps (fun _ _ => (assertion s u v k l t _).ready)

#print axioms assertion
#print axioms decide_formulas
end GapStudy.ThreeSort.Local.Obj
