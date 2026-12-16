import ZThree.GenericUniform

/-! A ground regular name, uniform in all readings. Equality with
an already regular ground predicate is checked by extending an
arbitrary condition to a generic filter. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G p q a : Obj D} {v : Generic W K P}
    {X : Type} {τ : Input D X} {R : Generic W K P → X → Prop}
    {F H : Obj D → Prop}

theorem Named.regular (t : Named τ R) (d : Forcing W K P) :
    ∃ F : X → Obj D → Prop, Delta W 1 (extra τ) (fun z => F z.1 z.2) ∧
      ∀ z, Active W τ z → Regular P (F z) ∧ ∀ v : Generic W K P, v.TrueAt (F z) ↔ R v z := by
  obtain ⟨F,s,e⟩ := t d
  refine ⟨fun z => Positive P (F z),?_,fun _ a => ⟨Positive.regular _ _,
    fun v => (v.positive (v.sectionSlice s a) (e _ a).1).trans ((e _ a).2 v)⟩⟩
  refine Delta.allPart d.rules false (Mark.const d.has) ?_
  intro Y υ π n y k
  refine ((sub_plain (n.pull (Mark.snd _ _)) k).delta _).imp d.rules
    (Delta.exPart d.rules false (Mark.const d.has) ?_)
  intro Z κ ρ l z r
  exact ((sub_plain (l.pull k) r).delta _).and d.rules
    (s.comp (((Subst.fst _ _).trans (n.trans l)).bind r))

theorem Forcing.filter [_root_.Countable M.R] [_root_.Countable M.F]
    (d : Forcing W K P) (m : mem p P) : ∃ v : Generic W K P, v.has p := by
  obtain ⟨v,k,_⟩ := generic_with d m (fun _ : Unit => fun _ => True)
    (fun _ _ l => ⟨_,.refl l,trivial⟩)
  exact ⟨v,k⟩

theorem Forcing.check [_root_.Countable M.R] [_root_.Countable M.F]
    (d : Forcing W K P) (m : mem p P) (r : Regular P F) :
    F p ↔ ∀ v : Generic W K P, v.has p → v.TrueAt F := by
  refine ⟨fun t _ h => ⟨_,h,t⟩,fun y => r.closed _ m ?_⟩
  intro q k l
  obtain ⟨v,w⟩ := d.filter k
  obtain ⟨z,b,t⟩ := y v (v.up m l w)
  obtain ⟨u,_,a,c⟩ := v.extend w b
  exact ⟨u,a.1,a.2,r.keep _ (v.legal b) t _ c⟩

theorem Forcing.identify [_root_.Countable M.R] [_root_.Countable M.F]
    (d : Forcing W K P) (m : mem p P) (r : Regular P F) (h : Regular P H)
    (e : ∀ v : Generic W K P, v.TrueAt F ↔ v.TrueAt H) :
    F p ↔ H p := by
  rw [d.check m r,d.check m h]
  exact forall_congr' fun v => imp_congr_right fun _ => e v

#print axioms Named.regular
#print axioms Forcing.identify
end GapStudy.ThreeSort.Local.Obj
