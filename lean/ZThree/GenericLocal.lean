import ZThree.GenericTruth

/-! Bounded predicates in the generic reading are supported by
ground names of cost at most Delta-one. Substitution is allowed
on all active assignments. This will justify induction there
without claiming that a generic subset of the critical ordinal
already belongs to the ground model. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G p q a : Obj D} {v : Generic W K P}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}
    {R S : X → Prop} {F H : X → Obj D → Prop} {b x y : X → Obj D}

namespace Generic

theorem rules (v : Generic W K P) : Rules W 1 := v.force.data.schemas.rules 1 le_rfl

def Supported (v : Generic W K P) (τ : Input D X) (R : X → Prop) :=
  ∃ F : X → Obj D → Prop, Delta W 1 (extra τ) (fun u => F u.1 u.2) ∧
    ∀ z, Active W τ z → Persistent P (F z) ∧ (v.TrueAt (F z) ↔ R z)

theorem sectionSlice (v : Generic W K P)
    (t : Delta W 1 (extra τ) (fun u => F u.1 u.2)) {z} (e : Active W τ z) :
    Slice W P (F z) :=
  v.rules.sep ((t false).comp ((Subst.constant e _).bind (Mark.id _))) v.force.has

theorem stated (v : Generic W K P)
    (t : Delta W 1 (extra τ) (fun u => F u.1 u.2))
    (k : ∀ z, Active W τ z → Persistent P (F z)) :
    v.Supported τ (fun z => v.TrueAt (F z)) := ⟨F,t,fun _ a => ⟨k _ a,Iff.rfl⟩⟩

theorem ground (v : Generic W K P) (t : Delta W 1 τ R) : v.Supported τ R :=
  ⟨fun z _ => R z,t.comp (.fst _ _),fun _ _ => ⟨(const_regular _ _).keep,v.fixed _⟩⟩

theorem plain (v : Generic W K P) (t : Plain W τ R) : v.Supported τ R := v.ground (t.delta _)

theorem pos (v : Generic W K P) (H : Gauge W K P G) (t : Mark W τ x) :
    v.Supported τ (fun z => v.TrueAt (Position W K (x z))) :=
  v.stated (H.position_delta t.fst (Mark.snd _ _)) fun _ _ => position_keep _ _ _ _

namespace Supported

theorem congr (t : v.Supported τ R) (e : ∀ x, Active W τ x → (R x ↔ S x)) : v.Supported τ S := by
  obtain ⟨F,d,h⟩ := t
  exact ⟨F,d,fun _ a => ⟨(h _ a).1,(h _ a).2.trans (e _ a)⟩⟩

theorem comp (t : v.Supported τ R) (m : Subst W υ τ π) : v.Supported υ (R ∘ π) := by
  obtain ⟨F,d,h⟩ := t
  exact ⟨F ∘ π,d.comp m.up,fun _ a => h _ (m.active a)⟩

theorem and (t : v.Supported τ R) (u : v.Supported τ S) : v.Supported τ (fun z => R z ∧ S z) := by
  obtain ⟨F,d,h⟩ := t
  obtain ⟨H,c,g⟩ := u
  refine ⟨fun z p => F z p ∧ H z p,d.and v.rules c,?_⟩
  intro z a
  obtain ⟨k,e⟩ := h _ a
  obtain ⟨l,b⟩ := g _ a
  exact ⟨fun _ m w _ r => ⟨k _ m w.1 _ r,l _ m w.2 _ r⟩,
    (v.conj k l).trans (and_congr e b)⟩

theorem or (t : v.Supported τ R) (u : v.Supported τ S) : v.Supported τ (fun z => R z ∨ S z) := by
  obtain ⟨F,d,h⟩ := t
  obtain ⟨H,c,g⟩ := u
  refine ⟨fun z p => F z p ∨ H z p,d.or v.rules c,?_⟩
  intro z a
  obtain ⟨k,e⟩ := h _ a
  obtain ⟨l,b⟩ := g _ a
  exact ⟨fun _ m w _ r => w.imp (fun y => k _ m y _ r) (fun y => l _ m y _ r),
    v.disj.trans (or_congr e b)⟩

theorem neg (t : v.Supported τ R) : v.Supported τ (fun z => ¬R z) := by
  obtain ⟨F,d,h⟩ := t
  refine ⟨fun z => Deny P (F z),?_,fun _ a =>
    ⟨Deny.keep _ _,(v.denied (v.sectionSlice d a) (h _ a).1).trans (not_congr (h _ a).2)⟩⟩
  refine Delta.neg (Delta.exPart v.rules false (Mark.const v.force.has) ?_)
  intro Y υ π m q t
  exact ((sub_plain (m.pull (Mark.snd _ _)) t).delta _).and v.rules
    (d.comp (((Subst.fst _ _).trans m).bind t))

theorem imp (t : v.Supported τ R) (u : v.Supported τ S) : v.Supported τ (fun z => R z → S z) :=
  (t.neg.or u).congr fun _ _ => by tauto

theorem iff (t : v.Supported τ R) (u : v.Supported τ S) : v.Supported τ (fun z => R z ↔ S z) :=
  ((t.imp u).and (u.imp t)).congr fun _ _ => iff_iff_implies_and_implies.symm

end Supported
end Generic

#print axioms Generic.Supported.and
#print axioms Generic.Supported.neg
end GapStudy.ThreeSort.Local.Obj
