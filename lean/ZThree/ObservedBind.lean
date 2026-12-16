import ZThree.Observed

/-! Ordinary quantifiers in the generic reading. Selectors are
uniformly compiled, including the two allowed recursive calls. -/
namespace GapStudy.ThreeSort.Local.Obj.Engine
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {Γ Δ : Context W K P G}
    {s : Γ.domain → Frame W K P G} {x y z : Γ.domain → Obj D}
    {R : Generic W K P → Γ.domain → Obj D → Prop}

theorem Observed.some (h : Observed Γ.plus (fun v u => R v u.val.1 u.val.2)) :
    Observed Γ (fun v u => ∃ y, Inside (Γ.site u).stage y ∧ R v u y) := by
  obtain ⟨θ,k⟩ := h
  refine ⟨.ex θ,?_⟩
  intro z s e v d
  have t := Γ.inside z
  rw [e] at t
  have m := s.collects θ t
  have b : Persistent P (fun p => ∃ y, mem y (level s.stage) ∧
      s.read (Arith.adjoin (Γ.read z) y) p θ) :=
    fun _ j ⟨y,u,q⟩ _ r => ⟨y,u,(s.canonical _ _).keep _ j q _ r⟩
  refine (v.positive m b).trans (v.witness.trans (exists_congr fun y => ?_))
  have l : mem y (level s.stage) ↔ Inside (Γ.site z).stage y :=
    by rw [e,mem_level]
  rw [l]
  exact and_congr_right fun u => k ⟨(z,y),u⟩ _ e _ d

theorem Observed.ex (h :
    ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
      ∀ y, Mark Δ y → Observed Δ (fun v z => R v (π z) (y z))) :
    Observed Γ (fun v u => ∃ y, Inside (Γ.site u).stage y ∧ R v u y) :=
  Observed.some (h _ (Pull.fst Γ) _ (Mark.snd Γ))

theorem Observed.all (h :
    ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
      ∀ y, Mark Δ y → Observed Δ (fun v z => R v (π z) (y z))) :
    Observed Γ (fun v u => ∀ y, Inside (Γ.site u).stage y → R v u y) :=
  (Observed.ex (R:=fun v z y => ¬R v z y) fun _ m _ t =>
    (h _ m _ t).neg).neg.congr fun _ _ => by simp

theorem Observed.part (c : Bool) (a : Term Γ x)
    (h : ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
      ∀ y, Mark Δ y → Observed Δ (fun v z => R v (π z) (y z))) :
    Observed Γ (fun v u => ∃ y, Part c y (x u) ∧ R v u y) := by
  refine (Observed.ex (R:=fun v z y => Part c y (x z) ∧ R v z y) ?_).congr ?_
  · intro Δ π m y k
    have l : Static Δ (fun z => Part c (y z) (x (π z))) := by
      cases c
      · exact k.term.mem (a.comp m)
      exact k.term.before (a.comp m)
    exact l.seen.and (h _ m _ k)
  exact fun _ _ => exists_congr fun _ => and_iff_right_of_imp fun q =>
    (a.inside _).before (part_prior q.1)

theorem Term.selected (a : Term Γ x) : Observed Γ (fun v u => v.position (x u)) :=
  a.position.seen fun _ => position_keep _ _ _ _

theorem Indexed.interior (e : Indexed Γ s) (a : Term Γ x) (b : Term Γ y) (c : Term Γ z) :
    Observed Γ (fun v u => v.marking (G:=G) (s u).stamp (x u) (y u) (z u)) := by
  refine (e.lower a b c).seen ?_
  intro u
  have d := a.inside u
  rw [e] at d
  have t := Scope.down (Scope.lower_level (s u).bound) ((mem_level _ _).mpr d)
  exact (gamma_regular (s u).gauge _ t _ _).keep

theorem Indexed.earlier (e : Indexed Γ s) (b : Term Γ y) (c : Term Γ z) :
    Observed Γ (fun v u => mem (y u) (s u).slot ∧
      v.marking (G:=G) (s u).stamp (ordinal (s u).stage) (y u) (z u)) := by
  have d (u) := gamma_regular (s u).gauge (s u).stamp (s u).bound (y u) (z u)
  refine ((e.same b c).seen (fun u => ((const_regular _ _).conj (d u)).keep)).congr ?_
  intro v u
  exact (v.conj (const_regular _ _).keep (d u).keep).trans
    (and_congr (v.fixed _) Iff.rfl)

#print axioms Observed.ex
#print axioms Indexed.interior
#print axioms Indexed.earlier
end GapStudy.ThreeSort.Local.Obj.Engine
