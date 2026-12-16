import ZThree.CapturedNames

/-! A bounded statement can be projected over the whole current
stage when successful outputs are known to lie in every fixed
position covering a given term. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}

variable {Q : Generic W K P → Query → Obj D → X → Obj D → Prop}

theorem Statement.project [_root_.Countable M.R] [_root_.Countable M.F]
    (p : Datum H τ x)
    (d : Statement H (extra τ) (fun v φ b z => Q v φ b z.1 z.2))
    (s : ∀ z, Active W τ z → ∀ A, W.has (ordinal A) → FixedPos W K (ordinal A) →
      Inside A (x z) → ∀ w, W.has w → ∀ v φ b, Q v φ b z w → Inside A w) :
    Statement H τ (fun v φ b z => ∃ w, partOf W b w ∧ Q v φ b z w) := by
  refine ⟨?_,?_,?_⟩
  · intro φ
    let F := fun (v : Generic W K P) (u : X × Obj D) (y : Obj D) =>
      (u.2=top D ∨ before y u.2) ∧ Q v φ u.2 u.1 y
    have f : Named (extra (extra τ)) (fun v u => F v u.1 u.2) := by
      have l := Subst.fst W (extra τ)
      have e := (Subst.fst W τ).trans l
      have t := l.pull (Mark.snd _ _)
      have a := Mark.snd W (extra τ)
      have j := (Plain.eq t (Mark.const H.numbers.zero)).or (Plain.before a t)
      exact (Named.ground (j.delta 1)).conj ((d.name φ).comp ((e.bind a).bind t))
    exact (supported_choice (R:=F) p.fst f fun _ k _ h j e _ a _ r =>
      s _ k.left _ h (.inr j) e _ a _ _ _ r.2).congr fun _ _ _ =>
        exists_congr fun _ => and_assoc.symm
  · intro v φ A a e z k
    have h := k.active (Scope.lower_level a)
    have b := p.bound (e.limit H.force.data.toWorking)
      (ordinal_lt.mp (e.allowed H.force.data.toWorking).2) z k
    constructor
    · rintro ⟨w,m,t⟩
      have q := (actual_part a (e.allowed H.force.data.toWorking)).mp m
      exact ⟨w,whole_part.mpr m.1,
        (d.same v φ a e _ (k.bind ((level_order _ _).mpr q))).mp t⟩
    rintro ⟨w,m,t⟩
    have y := s z h A a e b w m.1 v φ _ t
    exact ⟨w,(actual_part a (e.allowed H.force.data.toWorking)).mpr
      ((before_ordinal _ _).mpr y),
      (d.same v φ a e _ (k.bind ((mem_level _ _).mpr y))).mpr t⟩
  intro Γ f e π m
  refine (Engine.Observed.ex (R:=fun v u => Q v (f u).stamp (ordinal (f u).stage) (π u))
    (fun _ n _ y => d.localAt (e.comp n) _ ((m.comp n).bind y.term))).congr ?_
  intro v u
  have k : Admits (ordinal (f u).stage) :=
    ⟨(limit_iff _).mpr (f u).limit,ordinal_lt.mpr (f u).higher⟩
  exact exists_congr fun _ => and_congr
    (by rw [e,actual_part (f u).bound k,before_ordinal]) Iff.rfl

#print axioms Statement.project
end GapStudy.ThreeSort.Local.Obj.Lab
