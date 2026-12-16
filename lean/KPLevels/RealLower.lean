import KPLevels.OldPages
import Strong.Exact

/-! Every positive bare block has a placement. In particular all
same-program WO consequences of the fixed clock transfer to the
real-subdomain clock. -/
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
namespace OldClock
variable {p q u v : Time G} {z : Item G} {F T I E : B.F} {x y : B.R} {r s : ℕ}
    {U : Rel G}
attribute [local instance] ordNum

theorem write_old (h : band G p<nth G (r+1)) :
    write G r U F p z ↔ U p z := by
  apply or_iff_left
  rintro ⟨_,_,n,_⟩
  exact h.ne n.1

theorem next (h : Pages G r U) (s : RealClock.Scheme G) :
    ∃ R, Pages G (r+1) R := by
  obtain ⟨I,E,c⟩ := old_clock G
  obtain ⟨F,a⟩ := s.solve c.valid (step h.low r)
  refine ⟨_,uniform h.low F r,?_,?_,?_⟩
  · intro p z e
    exact (write_old (e.trans_lt (consecutive G (Nat.zero_lt_succ _)))).trans (h.old _ _ e)
  · intro j l p z e
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|k
    · have w : ¬ U p z := fun q => (h.off _ _ q).ne e
      exact (or_iff_right w).trans (row_equation c e a)
    have b := e.trans_lt (consecutive G (Nat.succ_lt_succ k))
    have w : OmegaY.PTO.Gap.Uniform.prev (write G r U F) p =
        OmegaY.PTO.Gap.Uniform.prev U p := by
      funext q z
      exact propext (and_congr_right fun m => write_old ((lower_band m).trans_lt b))
    rw [w]
    exact (write_old b).trans (h.eq j k p z e)
  rintro p z (b|⟨_,_,q,_⟩)
  · exact (h.off _ _ b).trans (consecutive G (Nat.lt_succ_self _))
  exact q.1.trans_lt (consecutive G (Nat.lt_succ_self _))

theorem pages (s : RealClock.Scheme G) (r) : ∃ R, Pages G r R := by
  induction r with
  | zero => exact ⟨_,pages_zero G⟩
  | succ r ih => obtain ⟨_,h⟩ := ih;exact next h s

theorem actual_rows (s : RealClock.Scheme G) (r : ℕ) :
    ∃ R : Rel G, Schedule.Blocks.Solution (B:=base G) r R := by
  obtain ⟨R,h⟩ := pages s (r+1)
  refine ⟨R,collect h.low,h.old,?_,?_⟩
  · rintro p z ⟨i,e⟩
    exact h.eq _ i.isLt p z e
  exact fun p z => h.off p z

theorem places (s : RealClock.Scheme G) (r : ℕ) :
    Bare.Placed (r+1) B.pred (Arithmetic.Reals B) := by
  letI := B.num
  letI := B.real
  rcases SetTree.Build.Relative.dichotomy G.ar with t|⟨a,h⟩
  · obtain ⟨P,j⟩ := actual_rows s r
    let N := Rich.ground G t
    have u : Aux.Joint.Packed.Instance r B.pred (Arithmetic.Reals B) :=
      ⟨Rich.base G,P,N.vl,N.ac,N.hc,N.no,⟨Rich.placed G⟩,j⟩
    exact (HeadClock.Segment.Assembly.realize u).restrict (Nat.succ_pos _) (by omega)
  exact Bare.Shell.bounded_case (Weak.Finite.plain (M:=B) (n:=0) Fin.elim0 G)
    (D:=G.ar) h (Nat.succ_pos _)

#print axioms actual_rows
#print axioms places
end OldClock
end
end GapStudy.GapNext.Rich

namespace GapStudy.RealClock
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
open GapStudy.GapNext
noncomputable section
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

theorem from_block {Q : Declared.Order} {r : ℕ}
    (h : Thin.Bare.proves (Thin.Bare.plus (r+1)) Q) : derives R Q :=
  (real_wo Q).mpr fun _ B s =>
    Strong.from_placed (Rich.OldClock.places s r) B.ar.model h

theorem from_clock {Q : Declared.Order} (h : derives Strong.S Q) : derives R Q := by
  obtain ⟨_,p⟩ := (Strong.exact_blocks _).mp h
  exact from_block p

theorem lower : OneY.PairPTO.alpha ≤ Fragments.size convention R :=
  Strong.exact_size.symm.trans_le
    (Fragments.upper convention fun _ h => Fragments.instance_le convention (from_clock h))

#print axioms from_clock
#print axioms lower
end
end GapStudy.RealClock
