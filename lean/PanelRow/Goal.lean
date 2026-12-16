import PanelRow.Red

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
    {i₀ j₀ k m n l b₀ y₀ x₀ R S V : (digits D t).N}

variable {ψ : Query} {δ β γ : Obj D}


/-! Support for the outer induction. The old endpoint may vary
between replies. Its code is quantified before it and the rank is
recovered from the old pivot. -/
theorem red_iff : RedLift t v G θ ψ d R c β h ↔
    Liftable A (sheet d) R ∧ Arith.Moves.slot A (sheet d) (center A R)=0 ∧
    RowLabel t d R c (Branch.trim (pos d (pivot A R)) h) ∧
    At h (pos d (pivot A R)) c ∧
    Branch.Reach v G θ ψ (pos d (minPt A R)) (pos d (pivot A R)) (pos d (center A R)) β h :=
  ⟨fun u => ⟨u.lift,u.red,u.color,u.map,u.route⟩,
    fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

/-- A resulting board before the Γ introduction. -/
def Growing (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D) (θ ψ : Query)
    (β s : Obj D) := ∃ c, before c β ∧ ∃ h, before h β ∧ ∃ z, before z c ∧ ∃ R,
  Cert v G θ c (exitSlot t (actualCode c z) R) (actualCode c z) ∧
  RedLift t v G θ ψ (actualCode c z) R c β h ∧ Insert t (actualCode c z) R c h s

theorem growing_iff : Growing t v G θ ψ β s ↔ ∃ d R c h,
    Cert v G θ c (exitSlot t d R) d ∧ RedLift t v G θ ψ d R c β h ∧ Insert t d R c h s := by
  constructor
  · rintro ⟨c,_,h,_,z,_,R,a,b,e⟩
    exact ⟨_,_,_,_,a,b,e⟩
  rintro ⟨d,R,c,h,a,b,e⟩
  obtain ⟨z,l,k,rfl⟩ := a
  exact ⟨c,b.bound,h,b.route.root.base.graph,z,l,R,⟨z,l,k,rfl⟩,b,e⟩

def Solved (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D) (θ ψ : Query)
    (β : Obj D) := ∀ z, before z β → Paint t v (actualCode β z) →
    RoomFor t β (Terms.tag D 0) (actualCode β z) → Growing t v G θ ψ β (actualCode β z) →
    Cert v G θ β (Terms.tag D 0) (actualCode β z)

variable [_root_.Countable M.R] [_root_.Countable M.F] [Reports H ψ]

theorem cert_RedLift {u : X → Obj D} (p : Datum H τ x) (q : Numeric H τ a)
    (l : Datum H τ y) (k : Datum H τ z) (r : Datum H τ u) :
    Statement H τ (fun v θ _ w => RedLift t v G θ ψ (x w) (a w) (y w) (z w) (u w)) := by
  have m : Statement H τ (fun v θ _ w =>
      Liftable A (sheet (x w)) (a w) ∧
      Arith.Moves.slot A (sheet (x w)) (center A (a w))=0 ∧
      RowLabel t (x w) (a w) (y w) (Branch.trim (pos (x w) (pivot A (a w))) (u w)) ∧
      At (u w) (pos (x w) (pivot A (a w))) (y w) ∧
      Branch.Reach v G θ ψ (pos (x w) (minPt A (a w))) (pos (x w) (pivot A (a w)))
        (pos (x w) (center A (a w))) (z w) (u w)) := by row_form
  exact m.congr fun _ _ _ _ _ _ => red_iff.symm

theorem cert_Growing (p : Datum H τ x) (q : Datum H τ y) :
    Statement H τ (fun v θ _ w => Growing t v G θ ψ (x w) (y w)) := by
  unfold Growing
  row_form

theorem growing_support (H : Gauge W K P G) [Reports H ψ] (v : Generic W K P) (θ : Query)
    (m : W.has β) : v.Supported (OneArg D) (Growing t v G θ ψ β) := by
  have p : Statement H (TwoArg D) (fun v θ _ z => Growing t v G θ ψ z.1 z.2) := by row_form
  exact (p.supported v θ (Mark.const H.numbers.zero)).comp
    ((Subst.one (Mark.const m)).bind (Mark.id W))

theorem cert_Solved (p : Datum H τ x) :
    Statement H τ (fun v θ _ w => Solved t v G θ ψ (x w)) := by
  unfold Solved
  row_form

theorem solved_support (H : Gauge W K P G) [Reports H ψ] (v : Generic W K P) (θ : Query) :
    v.Supported (OneArg D) (fun z => v.position z → Solved t v G θ ψ z) := by
  have p : Statement H (OneArg D) (fun v θ _ z => v.position z → Solved t v G θ ψ z) :=
    by row_form
  exact p.supported v θ (Mark.const H.numbers.zero)

#print axioms growing_support
#print axioms solved_support

end GapStudy.ThreeSort.Local.Obj.Lab

