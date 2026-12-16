import ZThree.BoundedChoice

/-! Bounded choice through the generic reading. A true cell at
a legal condition can be tested in a generic filter through that
condition. This also bounds the unbounded ground existential. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}

variable {R : Generic W K P → X → Obj D → Prop}

theorem supported_choice [_root_.Countable M.R] [_root_.Countable M.F]
    (p : Datum H τ x) (d : Named (extra τ) (fun v z => R v z.1 z.2))
    (k : ∀ u, Active W τ u → ∀ S, W.has (ordinal S) → High W K (ordinal S) →
      Inside S (x u) → ∀ w, W.has w → ∀ v, R v u w → Inside S w) :
    Named τ (fun v u => ∃ y, W.has y ∧ R v u y) := by
  intro a
  obtain ⟨F,h,m⟩ := d a
  refine ⟨fun u q => ∃ y, W.has y ∧ mem q P ∧ F (u,y) q,?_,?_⟩
  · refine bounded_choice H p.fst ?_ ?_
    · have l := Subst.fst W (extra τ)
      have e := (Subst.fst W τ).trans l
      exact ((Plain.mem (Mark.snd _ _).fst (Mark.const a.has)).delta _).and H.rules
        (h.comp ((e.bind (Mark.snd _ _)).bind (l.pull (Mark.snd _ _))))
    intro z s S u f i w y d'
    obtain ⟨v,t⟩ := a.filter d'.1
    exact k _ s.left S u f i w y v ((m _ (s.left.extra y)).2 v |>.mp ⟨_,t,d'.2⟩)
  intro z e
  refine ⟨?_,?_⟩
  · exact fun _ _ ⟨_,y,l,m'⟩ _ q => ⟨_,y,q.1,(m _ (e.extra y)).1 _ l m' _ q⟩
  intro v
  constructor
  · rintro ⟨q,t,y,l,_,g⟩
    exact ⟨y,l,((m _ (e.extra l)).2 v).mp ⟨q,t,g⟩⟩
  rintro ⟨y,l,g⟩
  obtain ⟨q,t,z⟩ := ((m _ (e.extra l)).2 v).mpr g
  exact ⟨q,t,y,l,v.legal t,z⟩

def partOf (W : Scope D) (b x : Obj D) :=
  W.has x ∧ (b=top D ∨ before x b)

theorem actual_part {u b : Obj D} (p : W.has b) (a : Admits b) :
    partOf W b u ↔ before u b := by
  have n : b≠top D := fun h => nat_zero _ (h ▸ a.2)
  exact ⟨fun h => h.2.resolve_left n,fun h => ⟨Scope.lower p h,.inr h⟩⟩

theorem whole_part {u : Obj D} :
    partOf W (top D) u ↔ W.has u := ⟨And.left,fun h => ⟨h,.inl rfl⟩⟩

#print axioms supported_choice
end GapStudy.ThreeSort.Local.Obj.Lab
