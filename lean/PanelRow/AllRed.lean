import PanelRow.Goal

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

variable [_root_.Countable M.R] [_root_.Countable M.F]


/-! Well-founded induction is invoked on an internally supported
predicate about all boards. External well-foundedness of arbitrary
model ordinals is not assumed. -/
def Smaller (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D) (θ ψ : Query)
    (β : Obj D) := ∀ γ, before γ β → Workspace v γ → Solved t v G θ ψ γ

theorem induction_red (H : Gauge W K P G) [Reports H ψ]
    (step : ∀ β, Workspace v β → Smaller t v G θ ψ β → Solved t v G θ ψ β)
    (e : Workspace v β) : Solved t v G θ ψ β := by
  have a := solved_support (ψ:=ψ) (t:=t) H v θ
  have u : ∀ x, mem x β → v.position x → Solved t v G θ ψ x := by
    refine a.induct e.present (fun _ _ _ _ a b => Plain.mem a b) (well_mem e.present) ?_
    intro x m ih p
    apply step _ ⟨Scope.down e.present m,p⟩
    intro y h r
    have b := (ord_before r.selected.ord p.ord).mp h
    exact ih _ ((ord_before r.selected.ord e.selected.ord).mp (trans h (earlier m))) b r.selected
  exact step _ e (fun x h r => u x ((ord_before r.selected.ord e.selected.ord).mp h) r.selected)

theorem Solved.permit (l : Solved t v G θ ψ β)
    (p : Plays t H v θ) (wb : W.has β) (a0 : RedLift t v G θ ψ d R c β h)
    (q : Cert v G θ c (exitSlot t d R) d) :
    ∃ s, Cert v G θ β (Terms.tag D 0) s ∧ Insert t d R c h s := by
  obtain ⟨s,ws,ps,r⟩ := a0.attach p wb q
  have b := a0.room H r ws ps
  have w := ps.display_in H ws ⟨wb,a0.route.root.base.right⟩ b
  have y := l _ w
  erw [ps.roundtrip] at y
  exact ⟨_,y ps b (growing_iff.mpr ⟨_,_,_,_,q,a0,r⟩),r⟩

/-- The premise below only asks for a family calculation with a
strictly smaller set of already available right endpoints. -/
theorem solve_step {n : ℕ} (E : Arena W K n) {H : Gauge W K P E.G} [Reports H ψ]
    (p : Plays t H v θ) (f : Answers t v E.G θ ψ) (wb : Workspace v β)
    (move : ∀ d R c h s, Cert v E.G θ c (exitSlot t d R) d → RedLift t v E.G θ ψ d R c β h →
      Insert t d R c h s → W.has s → Paint t v s → ∀ k u,
      Challenge t v E.G θ s k u → ∀ w, Got t v d k u w → Cert v E.G θ c (exitSlot t d R) w →
        ∃ y, W.has y ∧ Result t v s k u y ∧ Growing t v E.G θ ψ β y) :
    Solved t v E.G θ ψ β := by
  intro z h v0 r0 g0
  have k := rebase_owned H H.numbers.zero wb.present (Scope.lower wb.present h)
  refine defend p wb (Terms.tag_mem _ 0) k v0 r0 g0
    (growing_support H v θ wb.present) ?_ ?_
  · intro s _ _ _ a
    obtain ⟨d,R,c,h,q,b,e⟩ := growing_iff.mp a
    have m := Scope.lower wb.present b.bound
    unfold Good
    erw [e.code,b.lift.writes.stamp.rows]
    exact (b.usable (q.paint p m)).single E p f m q
  intro s ws y _ a k u x
  obtain ⟨d,R,c,h,q,b,e⟩ := growing_iff.mp a
  have m := Scope.lower wb.present b.bound
  obtain ⟨w,way,l⟩ := (e.extra b.lift.work (q.paint p m).base).receive y x p ws q
  obtain ⟨o,j,d',s'⟩ := move _ _ _ _ _ q b e ws y _ _ x w way l
  exact ⟨_,j,d',.inl s'⟩

#print axioms induction_red
#print axioms solve_step

end GapStudy.ThreeSort.Local.Obj.Lab
