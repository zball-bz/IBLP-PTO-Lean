import ZThree.SpanGuides

/-! Uniform names are selected before a generic reading. Their
ground definitions have cost at most Delta-one in the entire
assignment. This stronger order of quantifiers is needed to count
blocks for the high endpoint reflection.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G p q a : Obj D} {v : Generic W K P}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}
    {R S : Generic W K P → X → Prop} {F : X → Obj D → Prop}
    {x y : X → Obj D}

def Named (τ : Input D X) (R : Generic W K P → X → Prop) :=
  Forcing W K P → ∃ F : X → Obj D → Prop,
    Delta W 1 (extra τ) (fun z => F z.1 z.2) ∧
    ∀ z, Active W τ z → Persistent P (F z) ∧ ∀ v : Generic W K P, v.TrueAt (F z) ↔ R v z

theorem Forcing.rules (d : Forcing W K P) : Rules W 1 :=
  d.data.schemas.rules 1 le_rfl

namespace Named

theorem supported (h : Named τ R) (v : Generic W K P) :
    v.Supported τ (R v) := by
  obtain ⟨F,d,t⟩ := h v.force
  exact ⟨F,d,fun _ a => ⟨(t _ a).1,(t _ a).2 v⟩⟩

theorem comp (h : Named τ R) (m : Subst W υ τ π) :
    Named υ (fun v y => R v (π y)) := by
  intro d
  obtain ⟨F,q,t⟩ := h d
  exact ⟨F ∘ π,q.comp m.up,fun _ a => t _ (m.active a)⟩

theorem congr (h : Named τ R) (q : ∀ z, Active W τ z → ∀ v, R v z ↔ S v z) :
    Named τ S := by
  intro d
  obtain ⟨F,c,t⟩ := h d
  exact ⟨F,c,fun _ a => ⟨(t _ a).1,fun _ => ((t _ a).2 _).trans (q _ a _)⟩⟩

theorem ground {Q : X → Prop} (p : Delta W 1 τ Q) :
    Named τ (fun _ : Generic W K P => Q) :=
  fun _ => ⟨fun x _ => Q x,p.comp (.fst _ _),
    fun _ _ => ⟨(const_regular _ _).keep,fun v => v.fixed _⟩⟩

theorem conj (h : Named τ R) (k : Named τ S) :
    Named τ (fun v z => R v z ∧ S v z) := by
  intro d
  obtain ⟨F,p,t⟩ := h d
  obtain ⟨H,q,u⟩ := k d
  refine ⟨fun z p => F z p ∧ H z p,p.and d.rules q,?_⟩
  intro z a
  obtain ⟨r,e⟩ := t _ a
  obtain ⟨s,f⟩ := u _ a
  exact ⟨fun _ m w _ l => ⟨r _ m w.1 _ l,s _ m w.2 _ l⟩,
    fun v => (v.conj r s).trans (and_congr (e v) (f v))⟩

theorem neg (h : Named τ R) : Named τ (fun v z => ¬R v z) := by
  intro d
  obtain ⟨F,p,t⟩ := h d
  refine ⟨fun z => Deny P (F z),?_,fun _ a => ⟨Deny.keep _ _,fun v =>
    (v.denied (v.sectionSlice p a) (t _ a).1).trans (not_congr ((t _ a).2 v))⟩⟩
  refine Delta.neg (Delta.exPart d.rules false (Mark.const d.has) ?_)
  intro Y υ π m q u
  exact ((sub_plain (m.pull (Mark.snd _ _)) u).delta _).and d.rules
    (p.comp (((Subst.fst _ _).trans m).bind u))

theorem some {Q : Generic W K P → X → Obj D → Prop} (c : Bool)
    (a : Mark W τ x) (h : Named (extra τ) (fun v z => Q v z.1 z.2)) :
    Named τ (fun v u => ∃ y, Part c y (x u) ∧ Q v u y) := by
  intro d
  obtain ⟨F,p,t⟩ := h d
  refine ⟨fun u q => ∃ y, Part c y (x u) ∧ F (u,y) q,?_,?_⟩
  · refine Delta.exPart d.rules c a.fst ?_
    intro Z ξ π m z l
    exact p.comp ((((Subst.fst _ _).trans m).bind l).bind (m.pull (Mark.snd _ _)))
  intro u r
  have b := fun y (h : Part c y (x u)) =>
    t (u,y) (r.extra (Scope.lower (a.active r) (part_prior h)))
  exact ⟨fun _ m ⟨_,l,k⟩ _ e => ⟨_,l,(b _ l).1 _ m k _ e⟩,
    fun v => v.witness.trans (exists_congr fun _ => and_congr_right fun m => (b _ m).2 v)⟩

end Named
#print axioms Named.some
#print axioms Named.neg
end GapStudy.ThreeSort.Local.Obj
