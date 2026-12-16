import ZThree.ExtraQuery

/-! Reflecting an accepted witness. The original witness is not
required to be in the image of the inverse collapse. Its numerical
and graph constraints are carried by the single parameter x. -/
namespace GapStudy.ThreeSort.Local.Obj.Span
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A S T : Space D} {P G p b x i y : Obj D} {φ ψ : Query}
    (U : Span W K A P G φ)

theorem big_candidate (h : U.Below b) (k : Here i) (u : Inside U.B x)
    (v : Accept W K P G φ ψ (U.up b) i (U.j x) y p) :
    mem y (level A) ∧ Candidate W K A P G U.big ψ (U.up b) i (U.j x) y p := by
  obtain ⟨T,d⟩ := all_ordinals (U.up_ord h)
  have l := U.upper_lt h
  have z : T ≤ A := by
    rcases l with e|e
    · exact (ordinal_lt.mp (d.symm ▸ e)).1
    exact (ordinal_eq.mp (d.trans e)).1
  have m := U.target_upper h
  have e := (gamma_read U.gauge m (U.up_ord h) U.panel.stored U.panel.rows
    (ordinal_ord A) l k).mp v.1
  have t := ((U.panel.rows.evaluates l k).mp e).1
  have w : PredSet (U.up b) (level T) := d ▸ level_order _
  have y' := (w _).mpr t
  have yA := (mem_level _ _).mpr (((mem_level _ _).mp y').up z)
  have xA := (mem_level _ _).mpr (U.inv.large U.matchUp.toCondensed u)
  have j := (ask_iff U.gauge m (U.up_ord h) U.panel.stored U.panel.rows
    (ordinal_ord A) l k (Scope.lower_level (d.symm ▸ m)) w).mp v.2
  refine ⟨yA,t,⟨U.rank h k,e⟩,?_⟩
  refine (ψ.restrict_force (t:=level T) ?_ ?_ _ ?_ _).mpr j
  · intro y
    exact (w _).trans (and_iff_right_of_imp fun h =>
      (mem_level _ _).mpr (((mem_level _ _).mp ((w _).mpr h)).up z)).symm
  · intro n x y p a c
    exact ⟨fun f => f.2.2.2,fun f => ⟨U.rank h k,a,c,f⟩⟩
  intro n
  unfold values
  split_ifs
  · exact (mem_level _ _).mpr (U.named_slot k)
  · exact xA
  exact yA

theorem small_accept (h : U.Below b) (k : Here i) (u : Inside U.B x)
    (d : U.Ready) (m : mem y U.t)
    (e : Recognized W K A G U.big ψ U.t (U.up b) i (U.j x) y U.r) :
    Accept W K P G φ ψ b i x (U.f y) U.r := by
  have z := U.matchUp.iso.image _ ⟨m,U.matchUp.inside m⟩
  have v := U.local_step d h k (U.prior d b i) _ z _ (.refl U.top_valid)
  rw [U.inv.undo U.matchUp.toCondensed m] at v
  obtain ⟨S,t⟩ := all_ordinals (U.ord h)
  have l := U.sub_upper h
  have bS : PredSet b (level S) := t ▸ level_order _
  have s : S ≤ U.B := by
    rcases h with h|h
    · exact (ordinal_lt.mp (t.symm ▸ h)).1
    exact (ordinal_eq.mp (t.trans h)).1
  have a (n) : Inside U.B (values i x (U.f y) n) := by
    unfold values
    split_ifs
    · exact U.count_here k
    · exact u
    exact z
  have p := U.restricted_compare h k (U.prior d b i) ψ _ a (.refl U.top_valid)
  have q : U.j ∘ values i x (U.f y) = values i (U.j x) y := by
    funext n
    simp [values,apply_ite U.j,U.omega_fix k,U.inv.undo U.matchUp.toCondensed m]
  rw [q] at p
  refine ⟨(gamma_read U.gauge l (U.ord h) U.smallStored U.smallRows
    (ordinal_ord U.B) h k).mpr (v.mpr e.2.1.2),?_⟩
  rw [ask_iff U.gauge l (U.ord h) U.smallStored U.smallRows (ordinal_ord U.B)
    h k (Scope.lower_level (t.symm ▸ l)) bS]
  refine (ψ.restrict_force ?_ (fun _ _ _ _ _ _ => Iff.rfl) _
    (fun n => (mem_level _ _).mpr (a n)) _).mp (p.mpr e.2.2)
  intro y
  exact (bS _).trans (and_iff_right_of_imp fun h =>
      (mem_level _ _).mpr (((mem_level _ _).mp ((bS _).mpr h)).up s)).symm

theorem reflect (d : U.Ready) (v : FindAll W K A P G U.big ψ U.t U.q)
    (h : U.Below b) (k : Here i) (u : Inside U.B x)
    (s : Stronger P U.r p)
    (e : ∃ y, Accept W K P G φ ψ (U.up b) i (U.j x) y p) :
    ∃ y, Accept W K P G φ ψ b i x y U.r := by
  obtain ⟨y,l⟩ := e
  have f := v _ _ _ (U.upper_named h) (U.count_named k) (U.inv.into _ u)
  obtain ⟨z,m,w⟩ := f _ U.matchUp.extension _ s ⟨y,U.big_candidate h k u l⟩
  exact ⟨_,U.small_accept h k u d m w⟩

#print axioms reflect
end GapStudy.ThreeSort.Local.Obj.Span
