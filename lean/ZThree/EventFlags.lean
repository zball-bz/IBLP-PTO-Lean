import ZThree.LabCore

/-! A failed trace is paired with a finite relation listing the
positive endpoint calls made in it. The first coordinate is the
payload, the second the relation. A row may request many distinct
markers at one slot; it is not a function. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G t j a b i x : Obj D} {φ : Query} {H : Gauge W K P G}
    {X : Type} {τ : Input D X} {u v z : X → Obj D}

def Hit (t j x : Obj D) :=
  ∃ a, before a t ∧ ∃ b, before b t ∧ t=pair a b ∧ At b j x

theorem Hit.fields (e : Hit t j x) : before j t ∧ before x t := by
  obtain ⟨_,_,_,h,_,k⟩ := e
  exact ⟨trans k.bounds.1 h,trans k.bounds.2 h⟩

theorem hit_pair : Hit (pair a b) j x ↔ At b j x := by
  refine ⟨?_,fun e => ⟨a,(before_pair _ _).1,b,(before_pair _ _).2,rfl,e⟩⟩
  rintro ⟨_,_,_,_,e,k⟩
  obtain ⟨rfl,rfl⟩ := pair_injective e
  exact k

theorem hit_plain (h : Mark W τ u) (c : Mark W τ v) (l : Mark W τ z) :
    Plain W τ (fun s => Hit (u s) (v s) (z s)) := by
  refine Plain.existsPart true h ?_
  intro Y υ π m a t
  refine Plain.existsPart true (m.pull h) ?_
  intro Z κ ρ n b r
  let d := m.trans n
  exact (Plain.pair (d.pull h) (n.pull t) r).and
    (Plain.entry r (d.pull c) (d.pull l))

theorem hit_ground (h : Datum H τ u) (c : Datum H τ v) (l : Datum H τ z) :
    Ground H τ (fun s => Hit (u s) (v s) (z s)) := by
  refine Statement.existsPart true h ?_
  intro Y υ π m a t
  refine Statement.existsPart true (h.comp m) ?_
  intro Z κ ρ n b r
  let d := m.trans n
  exact ((h.comp d).eq ((t.comp n).pair r)).and (r.entry (c.comp d) (l.comp d))

def Timed (i t : Obj D) :=
  ∀ j, before j t → ∀ x, before x t → Hit t j x → mem j i

theorem timed_plain (h : Mark W τ u) (k : Mark W τ v) :
    Plain W τ (fun s => Timed (u s) (v s)) := by
  refine Plain.forallPart true k ?_
  intro Y υ π m j a
  refine Plain.forallPart true (m.pull k) ?_
  intro Z κ ρ n x b
  let d := m.trans n
  exact (hit_plain (d.pull k) (n.pull a) b).imp (Plain.mem (n.pull a) (d.pull h))

def Defends (v : Generic W K P) (G : Obj D) (φ : Query) (b i t : Obj D) :=
  ∀ j, before j t → ∀ x, before x t → Hit t j x →
    mem j i ∧ v.marking (G:=G) φ b j x

theorem defends_pair {v : Generic W K P} {c : Obj D} :
    Defends v G φ c i (pair a b) ↔
      ∀ j x, At b j x → mem j i ∧ v.marking (G:=G) φ c j x := by
  refine ⟨fun h _ _ m => ?_,fun h _ _ _ _ k => h _ _ (hit_pair.mp k)⟩
  have t := hit_pair (a:=a) |>.mpr m
  exact h _ t.fields.1 _ t.fields.2 t

#print axioms hit_ground
#print axioms defends_pair
end GapStudy.ThreeSort.Local.Obj.Lab
