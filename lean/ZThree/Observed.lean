import ZThree.PatternPrices

/-! Ordinary logical reading of the fixed forcing language.
The chosen pattern is independent of the generic filter and of
all the earlier tables varied by the context. -/
namespace GapStudy.ThreeSort.Local.Obj.Engine
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {Γ Δ : Context W K P G}
    {π : Δ.domain → Γ.domain} {x y : Γ.domain → Obj D}
    {R S : Generic W K P → Γ.domain → Prop} {Q : Γ.domain → Prop}

def Observed (Γ : Context W K P G) (R : Generic W K P → Γ.domain → Prop) :=
  ∃ θ : Pattern Γ.keys, ∀ u (s : Frame W K P G), Γ.site u=s.toFocus →
    ∀ v : Generic W K P, v.position (ordinal s.stage) →
      (v.TrueAt (fun p => s.read (Γ.read u) p θ) ↔ R v u)

theorem Static.seen (a : Static Γ Q) :
    Observed Γ (fun _ => Q) := by
  obtain ⟨θ,h⟩ := a
  refine ⟨θ,?_⟩
  rintro u s e v ⟨p,k,t⟩
  have d := h u
  rw [e] at d
  refine (v.iff_held k (s.canonical (Γ.read u) θ).keep (const_regular _ (Q u)).keep
    (fun q l => d q (s.keeps ⟨v.legal k,t⟩ l))).trans (v.fixed _)

theorem Represents.seen {F : Γ.domain → Obj D → Prop} (a : Represents Γ F)
    (b : ∀ u, Persistent P (F u)) :
    Observed Γ (fun v u => v.TrueAt (F u)) := by
  obtain ⟨θ,h⟩ := a
  refine ⟨θ,?_⟩
  rintro u s e v ⟨p,k,t⟩
  have d := h u
  rw [e] at d
  exact v.iff_held k (s.canonical (Γ.read u) θ).keep (b _) fun q l =>
    d q (s.keeps ⟨v.legal k,t⟩ l)

namespace Observed

theorem comp (a : Observed Γ R) (m : Pull Δ Γ π) :
    Observed Δ (fun v z => R v (π z)) := by
  obtain ⟨θ,h⟩ := a
  have t := m.marks
  unfold Mark at t
  choose f e using t
  refine ⟨θ.rename f,?_⟩
  intro z s u v k
  have b := h _ s ((m.same _).symm.trans u) v k
  have l := funext (fun i => e i z)
  change Γ.read (π z)=Δ.read z ∘ f at l
  rw [l] at b
  exact (exists_congr fun _ => and_congr Iff.rfl (Pattern.rename_eval _ _ _ _ _ _ _)).trans b

theorem congr (a : Observed Γ R) (e : ∀ v z, R v z ↔ S v z) : Observed Γ S := by
  obtain ⟨θ,h⟩ := a
  exact ⟨θ,fun _ _ c _ v => (h _ _ c _ v).trans (e _ _)⟩

theorem neg (a : Observed Γ R) : Observed Γ (fun v z => ¬R v z) := by
  obtain ⟨θ,h⟩ := a
  refine ⟨.neg θ,?_⟩
  intro u s e v k
  have t := Γ.inside u
  rw [e] at t
  exact (v.denied (s.decides θ t) (s.canonical _ _).keep).trans (not_congr (h _ _ e _ k))

theorem and (a : Observed Γ R) (b : Observed Γ S) :
    Observed Γ (fun v z => R v z ∧ S v z) := by
  obtain ⟨θ,h⟩ := a
  obtain ⟨η,d⟩ := b
  refine ⟨.and θ η,?_⟩
  intro u s e v k
  exact (v.conj (s.canonical (Γ.read u) θ).keep (s.canonical (Γ.read u) η).keep).trans
    (and_congr (h _ _ e _ k) (d _ _ e _ k))

theorem or (a : Observed Γ R) (b : Observed Γ S) :
    Observed Γ (fun v z => R v z ∨ S v z) :=
  (a.neg.and b.neg).neg.congr fun _ _ => by tauto

theorem imp (a : Observed Γ R) (b : Observed Γ S) :
    Observed Γ (fun v z => R v z → S v z) :=
  (a.neg.or b).congr fun _ _ => by tauto

theorem iff (a : Observed Γ R) (b : Observed Γ S) :
    Observed Γ (fun v z => R v z ↔ S v z) :=
  ((a.imp b).and (b.imp a)).congr fun _ _ => iff_iff_implies_and_implies.symm

end Observed
#print axioms Observed.neg
#print axioms Observed.and
end GapStudy.ThreeSort.Local.Obj.Engine
