import Strong.Request

namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
open Reduct Thin Thin.HeadClock
noncomputable section
variable {G : Local.Ground B}
open Windowed NameEval NameEval.Schedule
variable {I E J L y : B.R} {i j k n : B.N} {p q u v : Time G} {z : Item G} {F T : B.F} {r s : ℕ}
attribute [local instance] ordNum


/-! An external induction adjoins whole blocks. No simultaneous
choice of a sequence indexed by the internal naturals is used. -/
structure Pages (G : Ground B) (r : ℕ) (U : Rel G) : Prop where
  low : Uniform G U
  old : ∀ p z, band G p=nth G 0 → (U p z ↔ Listing.early p z)
  eq : ∀ s, s<r → ∀ p z, band G p=nth G (s+1) →
    (U p z ↔ process 0 (base G) p z (OmegaY.PTO.Gap.Uniform.prev U p))
  off : ∀ p z, U p z → band G p<nth G (r+1)

theorem consecutive (G : Ground B) : StrictMono (nth G) :=
  Aux.Joint.Packed.digits_strict (base G)

theorem lower_band (h : p<q) : band G p≤band G q := by
  rcases Prod.Lex.lt_iff.mp h with b|⟨b,_⟩
  · rcases Prod.Lex.lt_iff.mp b with l|⟨l,_⟩
    · exact l.le
    exact le_of_eq l
  exact le_of_eq (congrArg (fun i => (ofLex i).1) b)

theorem pages_zero (G : Ground B) : Pages G 0 Listing.early := by
  refine ⟨fun a b => Listing.early_low a b,fun _ _ _ => Iff.rfl,
    fun _ l => (Nat.not_lt_zero _ l).elim,?_⟩
  intro p z h
  exact (show band G p=nth G 0 from h.1).trans_lt (consecutive G (Nat.zero_lt_succ 0))

variable {U : Rel G}

theorem write_old (h : band G p<nth G (r+1)) :
    Write G r U F p z ↔ U p z := by
  apply or_iff_left
  rintro ⟨_,_,_,n,_⟩
  exact h.ne n.1

theorem Pages.next (h : Pages G r U) (t : SetTree.Build.Relative.Tall G.ar) (s : Strong.Scheme G) :
    ∃ R, Pages G (r+1) R := by
  obtain ⟨F,a⟩ := s.solve (ask_low h.low r)
  refine ⟨_,new_uniform h.low F r,?_,?_,?_⟩
  · intro p z e
    exact (write_old (e.trans_lt (consecutive G (Nat.zero_lt_succ _)))).trans (h.old _ _ e)
  · intro j l p z e
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|k
    · have w : ¬ U p z := fun q => (h.off _ _ q).ne e
      exact (or_iff_right w).trans (row_equation t e a)
    have b := e.trans_lt (consecutive G (Nat.succ_lt_succ k))
    have w : OmegaY.PTO.Gap.Uniform.prev (Write G r U F) p =
        OmegaY.PTO.Gap.Uniform.prev U p := by
      funext q z
      exact propext (and_congr_right fun m => write_old ((lower_band m).trans_lt b))
    rw [w]
    exact (write_old b).trans (h.eq j k p z e)
  rintro p z (b|⟨_,_,_,q,_⟩)
  · exact (h.off _ _ b).trans (consecutive G (Nat.lt_succ_self _))
  exact q.1.trans_lt (consecutive G (Nat.lt_succ_self _))

theorem pages (t : SetTree.Build.Relative.Tall G.ar) (s : Strong.Scheme G) (r) : ∃ R, Pages G r R := by
  induction r with
  | zero => exact ⟨_,pages_zero G⟩
  | succ r ih => obtain ⟨_,h⟩ := ih;exact h.next t s

theorem actual_rows (t : SetTree.Build.Relative.Tall G.ar) (s : Strong.Scheme G) (r : ℕ) :
    ∃ R : Rel G, Schedule.Blocks.Solution (B:=base G) r R := by
  obtain ⟨R,h⟩ := pages t s (r+1)
  refine ⟨R,collect h.low,h.old,?_,?_⟩
  · rintro p z ⟨i,e⟩
    exact h.eq _ i.isLt p z e
  exact fun p z => h.off p z

#print axioms actual_rows

end
end GapStudy.GapNext.Rich
