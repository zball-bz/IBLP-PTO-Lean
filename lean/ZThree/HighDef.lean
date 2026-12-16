import ZThree.GradeOne

/-! The actual high-position predicate has both existential and
universal level-one definitions. The list set and the first
uncountable stage are fixed parameters. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {X : Type} {τ : Input D X} {x : X → Obj D} {K : Space D}
    {r : ℕ}

theorem high_positive (h : Prepared W (r+1) K) (a : Mark W τ x) :
    Grade W false 1 τ (fun z => High W K (x z)) := by
  obtain ⟨t,l,_⟩ := h.toWorking.omega_level
  let Q := fun x => LimitOrdinal x ∧ mem (ordinal K) x ∧
    ∃ b, W.has b ∧ PredSet x b ∧ ∃ f, W.has f ∧ Onto (level K) b f ∧
      CheckLists (omegaObj D) (level K) b t f
  have p : Grade W false 1 τ (Q ∘ x) := by
    let s := h.schemas.rules 1 (by omega)
    refine s.both ((limit_plain a).grade _ _)
      (s.both ((Plain.mem (Mark.const h.first.1) a).grade _ _) (oneEx ?_))
    intro Y υ π m b k
    refine s.both ((pred_plain (m.pull a) k).grade _ _) (oneEx ?_)
    intro Z κ ρ n f q
    have e := Mark.const (τ:=κ) (Scope.lower_level h.first.1)
    have v := n.pull k
    exact ((plain_onto e v q).and
      (check_lists (Mark.const h.numbers.omega) e v (Mark.const l.1) q)).grade _ _
  refine p.congr ?_
  intro z d
  change Q (x z) ↔ _
  unfold Q High
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_,?_⟩)
  · rintro ⟨b,u,e,f,v,q,m⟩ c _ t
    have y := (check_iff h.numbers (Scope.lower_level h.first.1) u l v q).mp m
    exact e.unique t ▸ y
  intro q
  obtain ⟨b,u,e⟩ := pred_exists (a.active d)
  obtain ⟨f,v,p⟩ := h.cover _ u
  exact ⟨b,u,e,f,v,p,(check_iff h.numbers (Scope.lower_level h.first.1) u l v p).mpr (q b u e)⟩

theorem high_negative (h : Prepared W (r+1) K) (a : Mark W τ x) :
    Grade W true 1 τ (fun z => High W K (x z)) := by
  let s := h.schemas.rules 1 (by omega)
  refine s.both ((limit_plain a).grade _ _)
    (s.both ((Plain.mem (Mark.const h.first.1) a).grade _ _) (oneAll ?_))
  intro Y υ π m b k
  have q : Grade W true 1 υ (fun z => Sealed W (b z)) := by
    refine oneAll ?_
    intro Z κ ρ n g l
    exact ((map_plain (Mark.const h.numbers.omega) (n.pull k) l).imp
      (Plain.mem l (n.pull k))).grade _ _
  exact (s.either ((pred_plain (m.pull a) k).neg.grade _ _) q).congr fun _ _ => by tauto

theorem high_delta (h : Prepared W (r+1) K) (a : Mark W τ x) :
    Delta W 1 τ (fun z => High W K (x z)) := by
  rintro (_|_)
  · exact high_positive h a
  exact high_negative h a

#print axioms high_delta
end GapStudy.ThreeSort.Local.Obj
