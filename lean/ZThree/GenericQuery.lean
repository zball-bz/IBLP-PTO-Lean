import ZThree.GenericInduction

/-! The forcing truth lemma for an arbitrary query, using its
actual table of earlier cells. Witnesses range over the old stage.
No external sequence of witnesses is added to the domain. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space Clock
open Engine (Frame)
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G p x y : Obj D} {φ ψ : Query}
    {σ : ℕ → Obj D}

namespace Generic
variable (v : Generic W K P) (s : Frame W K P G)

def symbols (v : Generic W K P) (s : Frame W K P G) : Symbols D :=
  fun n x y _ => v.TrueAt (s.symbols n x y)

def ordinary (v : Generic W K P) (s : Frame W K P G) (σ : ℕ → Obj D) (φ : Query) :=
  φ.Sat (level s.stage) (v.symbols s) σ (omegaObj D)

theorem query (φ : Query) (u : ∀ i, W.has (σ i)) :
    v.TrueAt (fun p => φ.Force P (level s.stage) s.symbols σ p) ↔ v.ordinary s σ φ := by
  have a := Scope.lower_level s.bound
  have d := Scope.down s.gauge.numbers.omega s.number
  have h := fun (τ : Input D (Obj D)) (i : ℕ) => Mark.const (τ:=τ) (u i)
  unfold ordinary
  induction φ generalizing σ with
  | eq | mem | order => exact v.fixed _
  | relation => rfl
  | neg t ih =>
    have w := s.gauge.force_delta (Mark.const s.present) (Mark.const s.bound)
      (Mark.const d) (Mark.const a) (Mark.id _)
      (σ:=fun _ => σ) (h _) t
    rw [Query.Sat]
    exact (v.denied (v.rules.sep (w false) v.force.has)
      (t.regular s.stable _ σ).keep).trans (not_congr (ih u h))
  | and t z ih jh =>
    rw [Query.Sat]
    exact (v.conj (t.regular s.stable _ σ).keep
      (z.regular s.stable _ σ).keep).trans (and_congr (ih u h) (jh u h))
  | ex j t ih =>
    let R := fun y p => t.Force P (level s.stage) s.symbols (update σ j y) p
    have w : Slice W P (fun p => ∃ y, mem y (level s.stage) ∧ R y p) := by
      refine v.rules.sep (b:=false) (v.rules.existsPart false (Mark.const a) ?_) v.force.has
      intro Y υ π m y k
      exact s.gauge.force_delta (Mark.const s.present) (Mark.const s.bound)
        (Mark.const d) (Mark.const a) (m.pull (Mark.id _))
        (σ:=fun z => update σ j (y z)) ((show Marked W υ (fun _ => σ)
          from fun _ => Mark.const (u _)).updateValue j k) t false
    have b : Persistent P (fun p => ∃ y, mem y (level s.stage) ∧ R y p) :=
      fun _ m ⟨y,h,f⟩ _ l => ⟨y,h,(t.regular s.stable _ _).keep _ m f _ l⟩
    refine (v.positive w b).trans (v.witness.trans (exists_congr fun y =>
      and_congr_right fun l => ?_))
    have z : ∀ i, W.has (update σ j y i) := by
      intro i
      by_cases e : i=j
      · subst i;rw [update_self];exact Scope.down a l
      rw [update_of_ne e]
      exact u _
    exact ih z (fun _ _ => Mark.const (z _))

theorem run :
    v.marking (G:=G) s.stamp (ordinal s.stage) s.slot x ↔
      Inside s.stage x ∧ v.TrueAt (Position W K (ordinal s.stage)) ∧
      v.ordinary s (inputs s.slot x) s.stamp := by
  have t (m : Inside s.stage x) := v.query s s.stamp (σ:=inputs s.slot x)
    (fun i => Scope.down (Scope.lower_level s.bound) ((mem_level _ _).mpr
      (by unfold inputs;split_ifs;exact s.slot_inside;exact m)))
  constructor
  · rintro ⟨p,h,l⟩
    obtain ⟨m,a,w⟩ := s.runs.mp l
    exact ⟨m,⟨p,h,a.2⟩,(t m).mp ⟨p,h,w⟩⟩
  rintro ⟨m,⟨p,h,l⟩,e⟩
  obtain ⟨q,j,a⟩ := (t m).mpr e
  obtain ⟨r,b,d,f⟩ := v.extend h j
  exact ⟨r,b,s.runs.mpr ⟨m,⟨d.1,position_keep _ _ _ _ _ (v.legal h) l _ d⟩,
    (s.stamp.regular s.stable _ _).keep q (v.legal j) a r f⟩⟩

end Generic
#print axioms Generic.query
#print axioms Generic.run
end GapStudy.ThreeSort.Local.Obj
