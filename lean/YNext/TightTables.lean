import YNext.TightBundle

/-! Old partial solutions of the four-coordinate recursion.
They are sets of pairs (marker, position) in the head. Taking a
union of correct answers is expressed by quantifying over old
sets, without an extra parameter. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

open Hull (Core Low Rich)
variable {δ : Hull.Gate B}

open YNext.Inside.Inner (Unary Relation)
variable {p₀ q₀ r₀ : B.O}


def MatrixAt (g : B.O) (U : Moment B (m+1)) (s : B.O) :=
  Mem B.rel (box (packet U) s) g

theorem view_MatrixAt (p : Object B Γ v) (q : Seen B Γ t₁) (r : Object B Γ u) :
    Def B.H Γ (fun z => MatrixAt (v z) (t₁ z) (u z)) := by
  unfold MatrixAt;inside_form

theorem known_matrix (p : Object B Γ u) (m : ℕ) :
    Knows B Γ (m:=m+1) (fun z => MatrixAt (u z)) := by
  intro Z Δ π q a x h e
  exact view_MatrixAt (p.comp _ q) h (object e)

theorem knew_until (p : Knows B Γ F) (q : Seen B Γ t₁) :
    Knows B Γ (fun z => Until (t₁ z) (F z)) := by
  intro Z Δ π a u x h e
  exact (h.before (q.comp a)).and (p _ a _ _ h e)

variable (Φ : Script B (m+1))

def respond (R : Table B (m+1)) (U : Moment B (m+1)) (s : B.O) :=
  Φ.body U s (Until U R)

theorem view_respond (h : Knows B Γ F) (p : Seen B Γ t₁) (q : Object B Γ u) :
    Def B.H Γ (fun z => respond Φ (F z) (t₁ z) (u z)) := by
  refine useObj q (P:=fun z => respond Φ (F z.1) (t₁ z.1) z.2) ?_
  have v := Map.fst B.H Γ (Clock.slot B)
  exact Φ.small _ Prod.snd _ (p.comp v) (Term.snd _ _ _) (knew_until (read_comp h v) (p.comp v))

def Through (g : B.O) (U : Moment B (m+1)) :=
  ∀ V, V≤U → ∀ x, MatrixAt g V x ↔ respond Φ (MatrixAt g) V x

theorem view_Through (p : Object B Γ u) (q : Seen B Γ t₁) :
    Def B.H Γ (fun z => Through Φ (u z) (t₁ z)) := by
  refine Clock.allMoment ?_
  intro Z Δ π a x d
  refine (leTime d (q.comp a)).imp (allObj ?_)
  intro J Θ ρ b y t
  have r := p.comp _ (a.trans b)
  exact (view_MatrixAt r (d.comp b) t).iff (view_respond Φ (known_matrix r m) (d.comp b) t)

def unionAt (U : Moment B (m+1)) (s : B.O) :=
  ∃ g, Through Φ g U ∧ MatrixAt g U s

theorem view_unionAt (q : Seen B Γ t₁) (h : Object B Γ u) :
    Def B.H Γ (fun z => unionAt Φ (t₁ z) (u z)) :=
  exObj (fun _ a _ d => (view_Through Φ d (q.comp a)).and
    (view_MatrixAt d (q.comp a) (h.comp _ a)))

theorem known_union (Γ : Set (Y→B.U)) : Knows B Γ (fun _ => unionAt Φ) :=
  fun _ _ _ _ _ _ p t => view_unionAt Φ p (object t)

def Precise (U : Moment B (m+1)) :=
  (∃ g, Through Φ g U) ∧ ∀ g, Through Φ g U → ∀ s,
      MatrixAt g U s ↔ respond Φ (unionAt Φ) U s

theorem view_Precise (q : Seen B Γ t₁) :
    Def B.H Γ (fun z => Precise Φ (t₁ z)) := by
  refine Local.Def.and (exObj (fun _ p _ h => view_Through Φ h (q.comp p))) (allObj ?_)
  intro Z Δ π a x t
  refine (view_Through Φ t (q.comp a)).imp (allObj ?_)
  intro J Θ ρ b y d
  have v := q.comp (a.trans b)
  exact (view_MatrixAt (t.comp _ b) v d).iff (view_respond Φ (known_union Φ _) v d)

#print axioms known_union
#print axioms view_Precise
end
end YNext.Inside.Language
