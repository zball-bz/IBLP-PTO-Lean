import ZThree.LongSingle

/-! The interpretation of the additional request formula is
known uniformly for all generic readings. Thus an occurrence of
the full reflection test can be checked by a bounded statement
using the positive gamma oracle and the concrete request relation.
-/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}

variable {ψ : Query} {α β : Obj D} {a' b' c' : X → Obj D}

class Reports (H : Gauge W K P G) (ψ : Query) : Prop where
  ticket : ∃ t : History.TrueArithmetic M, ∀ (v : Generic W K P) (θ : Query), Answers t v G θ ψ

theorem reports_of [_root_.Countable M.R] [_root_.Countable M.F]
    (h : Engine.Tests G ψ (program t H).request) : Reports H ψ :=
  ⟨⟨t,fun v θ => answers_of h v θ⟩⟩

def Inspect (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D) (θ : Query)
    (a i x : Obj D) :=
  ∃ d, before d a ∧ v.marking (G:=G) θ a i d ∧ Report t x d

theorem cert_Inspect (p : Datum H τ x) (q : Datum H τ y) (s : Datum H τ z) :
    Statement H τ (fun v θ _ u => Inspect t v G θ (x u) (y u) (z u)) := by
  unfold Inspect
  lab_form

theorem check_inspect (p : Answers t v G θ ψ) (q : W.has α) (e : v.position α)
    (a : before d α) : Inspect t v G θ α i d ↔ ∃ y, v.verifies G θ ψ α i d y := by
  constructor
  · rintro ⟨y,b,h,r⟩
    exact ⟨_,(p q e h.facts.2.1 a b).mpr ⟨h,r⟩⟩
  rintro ⟨y,h⟩
  have l := h.chosen.facts
  exact ⟨_,l.2.2.1,(p q e l.2.1 a l.2.2.1).mp h⟩

def Reviews (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D)
    (θ : Query) (a b g i : Obj D) :=
  ∀ x, before x g → ∀ y, before y g → At g x y →
    Inspect t v G θ b i y → Inspect t v G θ a i x

theorem cert_Reviews (p : Datum H τ x) (q : Datum H τ y) (s : Datum H τ z)
    (r : Datum H τ a') :
    Statement H τ (fun v θ _ u => Reviews t v G θ (x u) (y u) (z u) (a' u)) := by
  unfold Reviews
  lab_form

theorem review_iff (p : Answers t v G θ ψ) (a : W.has α) (b : W.has β)
    (r : v.position α) (s : v.position β) (l : before g β) (z : Segment α g) :
    Reviews t v G θ α β g i ↔ Branch.Reflects v G θ ψ α β g i := by
  constructor
  · intro f x y m h
    exact (check_inspect p a r (z.dom m)).mp (f _ m.bounds.1 _ m.bounds.2 m
      ((check_inspect p b s (trans m.bounds.2 l)).mpr h))
  intro f x _ y h j k
  exact (check_inspect p a r (z.dom j)).mpr (f _ _ j
    ((check_inspect p b s (trans h l)).mp k))

#print axioms review_iff
end GapStudy.ThreeSort.Local.Obj.Lab
