import ZThree.ReplyBound

/-! An unbounded existential whose successful outputs already
lie at every high position containing the supplied datum has
a Delta-one test. The negative side needs no choice of a least
upper bound. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}

variable {R : X → Obj D → Prop}

theorem bounded_choice (H : Gauge W K P G) (p : Datum H τ x)
    (m : Delta W 1 (extra τ) (fun z => R z.1 z.2))
    (f : ∀ u, Active W τ u → ∀ S, W.has (ordinal S) → High W K (ordinal S) →
      Inside S (x u) → ∀ w, W.has w → R u w → Inside S w) :
    Delta W 1 τ (fun u => ∃ w, W.has w ∧ R u w) := by
  rintro (_|_)
  · exact oneEx fun _ n _ a => (m false).comp (n.bind a)
  have q : Grade W true 1 τ (fun u => ∀ b, W.has b →
      High W K b → before (x u) b → ∃ y, before y b ∧ R u y) := by
    refine oneAll ?_
    intro Y υ π n b k
    have c : Delta W 1 υ (fun z => before (x (π z)) (b z)) := by
      have a := p.graph.comp n.up
      rintro (_|_)
      · refine Grade.sig.mpr ?_
        have e : Grade W false 1 υ (fun z => ∃ w, W.has w ∧
            x (π z)=w ∧ before w (b z)) := by
          exact oneEx fun _ l _ v => H.rules.both ((a false).comp (l.bind v))
            ((Plain.before v (l.pull k)).grade _ _)
        exact Grade.sig.mp (e.congr fun _ h =>
          ⟨fun ⟨_,_,rfl,t⟩ => t,fun t => ⟨_,p.owned _ (n.active h),rfl,t⟩⟩)
      have e : Grade W true 1 υ (fun z => ∀ w, W.has w →
          x (π z)=w → before w (b z)) := by
        exact oneAll fun _ l _ v => ((a.comp (l.bind v)).imp H.rules
          ((Plain.before v (l.pull k)).delta _)) true
      exact e.congr fun _ h =>
        ⟨fun t => t _ (p.owned _ (n.active h)) rfl,fun t _ _ w => w ▸ t⟩
    exact ((high_delta H.force.data k).imp H.rules (c.imp H.rules
      (Delta.exPart H.rules true k (fun _ l _ v => m.comp ((n.trans l).bind v))))) true
  refine q.congr ?_
  intro u d
  constructor
  · intro e
    obtain ⟨S,h,k,l⟩ := high_cover H.force.data (p.owned _ d)
    obtain ⟨w,y,r⟩ := e _ h k ((before_ordinal _ _).mpr l)
    exact ⟨w,Scope.lower h y,r⟩
  rintro ⟨w,t,r⟩ b h k l
  obtain ⟨S,rfl⟩ := all_ordinals k.1.1
  exact ⟨w,(before_ordinal _ _).mpr (f u d S h k ((before_ordinal _ _).mp l) w t r),r⟩

#print axioms bounded_choice
end GapStudy.ThreeSort.Local.Obj.Lab
