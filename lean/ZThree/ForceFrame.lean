import ZThree.ForceInterpret

/-! Concrete environments for uniform recursive formulas. The
formula producing the preceding table may be varied independently
of the formula being compiled. At every named interior endpoint
the lower signal equals a fresh evaluation of gamma. -/
namespace GapStudy.ThreeSort.Local.Obj.Engine
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K B : Space D} {P G p x y i j : Obj D} {φ ψ : Query}

structure Frame (W : Scope D) (K : Space D) (P G : Obj D) extends Focus W K P G where
  gauge : Gauge W K P G
  stamp : Query
  present : W.has history
  table : Clock.Table W K P G stamp (ordinal stage) history

namespace Frame
variable (s : Frame W K P G)

theorem obtain_frame (H : Gauge W K P G) (a : W.has (ordinal B)) (l : Limit B)
    (b : counts D < B) (r : Here i) (φ : Query) :
    ∃ s : Frame W K P G, s.stage=B ∧ s.slot=i ∧ s.stamp=φ := by
  obtain ⟨g,d,q⟩ := Clock.table H φ a (ordinal_ord _)
  exact ⟨⟨⟨B,a,l,b,i,r,g,q.signal_regular H a (ordinal_ord _) d
    (mem_clock.mpr ⟨.inr rfl,r⟩)⟩,H,φ,d,q⟩,rfl,rfl,rfl⟩

theorem lower (v : Inside s.stage x) :
    s.symbols 2 (pair x j) y p ↔ Gamma W K P G s.stamp x j y p := by
  change Lower _ (ordinal s.stage) (pair x j) y p ↔ _
  rw [lower_pair]
  constructor
  · rintro ⟨u,h,k⟩
    exact (gamma_read s.gauge (Scope.down s.bound u) ((mem_ordinal _ _).mp u).2
      s.present s.table (ordinal_ord _) (.inl u) h).mpr k
  intro h
  have u := (mem_ordinal _ _).mpr ⟨v,h.1⟩
  exact ⟨u,h.2.1,(gamma_read s.gauge (Scope.down s.bound u) h.1 s.present s.table
    (ordinal_ord _) (.inl u) h.2.1).mp h⟩

theorem same :
    s.symbols 3 j y p ↔ mem j s.slot ∧ Gamma W K P G s.stamp (ordinal s.stage) j y p := by
  change Same _ (ordinal s.stage) _ j y p ↔ _
  rw [same_iff]
  refine and_congr_right fun h => ?_
  exact (gamma_read s.gauge s.bound (ordinal_ord _) s.present s.table
    (ordinal_ord _) (.inr rfl) ((ordinal_ord _).1 _ s.number _ h)).symm

theorem runs :
    Gamma W K P G s.stamp (ordinal s.stage) s.slot x p ↔
      Inside s.stage x ∧ s.valid p ∧
      s.stamp.Force P (level s.stage) s.symbols (inputs s.slot x) p := by
  rw [gamma_read s.gauge s.bound (ordinal_ord _) s.present s.table (ordinal_ord _)
    (.inr rfl) s.number,s.table.evaluates (.inr rfl) s.number,body_level s.bound,
    before_ordinal]
  exact and_congr Iff.rfl and_assoc.symm

theorem asks :
    Ask W K P G s.stamp ψ (ordinal s.stage) s.slot x y p ↔
      ψ.Force P (level s.stage) s.symbols (values s.slot x y) p :=
  ask_iff s.gauge s.bound (ordinal_ord _) s.present s.table (ordinal_ord _)
    (.inr rfl) s.number (Scope.lower_level s.bound) (level_order _)

end Frame

variable {Γ Δ : Context W K P G} {π : Δ.domain → Γ.domain}
    {s : Γ.domain → Frame W K P G} {u v w : Γ.domain → Obj D}

def Indexed (Γ : Context W K P G) (s : Γ.domain → Frame W K P G) :=
  ∀ z, Γ.site z=(s z).toFocus

theorem Indexed.comp (h : Indexed Γ s) (m : Pull Δ Γ π) : Indexed Δ (s ∘ π) :=
  fun z => (m.same z).trans (h _)

theorem Term.position (t : Term Γ u) :
    Represents Γ (fun z p => Position W K (u z) p) := t.signal 0 t

theorem Term.good (t : Term Γ u) :
    Static Γ (fun z => Obj.mem (u z) G) := t.signal 1 t

theorem Indexed.lower (h : Indexed Γ s) (a : Term Γ u) (b : Term Γ v) (c : Term Γ w) :
    Represents Γ (fun z => Gamma W K P G (s z).stamp (u z) (v z) (w z)) := by
  refine ((a.pair b).signal 2 c).congr ?_
  intro z p _
  have t := a.inside z
  rw [h] at t ⊢
  exact (s z).lower t

theorem Indexed.same (h : Indexed Γ s) (b : Term Γ v) (c : Term Γ w) :
    Represents Γ (fun z p => mem (v z) (s z).slot ∧
      Gamma W K P G (s z).stamp (ordinal (s z).stage) (v z) (w z) p) := by
  refine (b.signal 3 c).congr ?_
  intro z p _
  rw [h]
  exact (s z).same

#print axioms Frame.runs
#print axioms Indexed.lower
#print axioms Indexed.same
end GapStudy.ThreeSort.Local.Obj.Engine
