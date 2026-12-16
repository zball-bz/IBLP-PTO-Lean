import GapBridge.FinitePair
import OneYTruth.PairPTO.Exact

/-!
The whole output lies below one fixed round table, not merely below the
supremum over all widths. The seven columns are the two triples of
Layout.simulation and one sentinel. An eighth column accounts for the
greatest element of the full witness.
-/
namespace OmegaY.PTO.Gap.Comp.Compact
open Ordinal OneY.PairPTO OneY.PairPTO.Calibration

theorem marked_rank {r s l : ℕ} (p : Replay r s l) (hs : 0 < s) (x : Source.Point r)
    {D : Scores} {t z : ℕ} (h : p.Mark x t z D) (a : Acc (R s) (z+1,D)) :
    typein Source.lt x ≤ a.rank := by
  induction x using (sourceOrder r).wf.induction generalizing D z t with
  | h x ih =>
    apply le_of_forall_lt
    intro o l
    obtain ⟨y,rfl⟩ := typein_surj Source.lt (l.trans (typein_lt_type _ x))
    have j := (typein_lt_typein Source.lt).mp l
    obtain ⟨v,n,E,u,b⟩ := p.descend hs h j
    have step : R s (n+1,E) (z+1,D) := u
    exact (ih y j b (a.inv step)).trans_lt (a.rank_lt_of_rel step)

theorem full_at_seven (r : ℕ) :
    fullType r ≤ Order.succ (roundRank (s:=r+2) (by omega) 7) := by
  have top : typein Source.lt (Source.right r) ≤ roundRank (s:=r+2) (by omega) 7 :=
    marked_rank (Layout.simulation r) (by omega) _ (Layout.simulation r).initial
      (round_accessible (by omega) _)
  apply le_of_forall_lt
  intro o h
  obtain ⟨y,rfl⟩ := typein_surj (@Source.lt r) h
  apply Order.lt_succ_iff.mpr
  rcases Source.right_top y with e|e
  · rw [e];exact top
  exact ((typein_lt_typein Source.lt).mpr e).le.trans top

theorem bound_width (r : ℕ) :
    kappa r ≤ roundRank (s:=r+2) (by omega) 8 :=
  (kappa_minimal (Source.pair r)).trans
    ((full_at_seven r).trans (Order.succ_le_iff.mpr (roundRank_strict _ (show 7<8 by decide))))

theorem finite_window {r m : ℕ} (h : 0<r) (S : Aux.Signature 0 r m) (Q : Presentation)
    (d : Aux.Refute (Aux.theory S) (Aux.target Q)) :
    Q.otp ≤ roundRank (s:=r+4) (by omega) 8 :=
  (FinitePair.pair_bound h S Q d).trans (bound_width _)

theorem finite_window_sup {r m : ℕ} (h : 0<r) (S : Aux.Signature 0 r m) :
    sSup {o | ∃ Q : Presentation, Aux.Refute (Aux.theory S) (Aux.target Q) ∧ Q.otp=o} ≤
      roundRank (s:=r+4) (by omega) 8 := by
  apply csSup_le'
  rintro _ ⟨Q,p,rfl⟩
  exact finite_window h S Q p

#print axioms marked_rank
#print axioms full_at_seven
#print axioms bound_width
#print axioms finite_window
#print axioms finite_window_sup
end OmegaY.PTO.Gap.Comp.Compact
