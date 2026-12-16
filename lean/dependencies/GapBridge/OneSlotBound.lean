import GapBridge.OneSlotLayout
import GapBridge.NoOrdinalInduction

/-! A fixed seven-column upper bound in which the top band
is used only at row zero, with the actual filled scores of 1-Y. -/
namespace OneY.PairPTO.SingleTop
open Ordinal

def R (s : ℕ) (x y : ℕ × Scores) : Prop := SingleRound s y.1 y.2 x.1 x.2

theorem acc {s : ℕ} (hs : 0 < s) (n : ℕ) : Acc (R s) (start n) :=
  by
    suffices h : ∀ x, Acc (OneY.PairPTO.R s) x → Acc (R s) x from h _ (round_accessible hs _)
    intro x hx
    induction hx with
    | intro x _ ih => exact .intro _ fun y hy => ih y (SingleRound.normal hy)

noncomputable def rank {s : ℕ} (hs : 0 < s) (n : ℕ) := (acc hs n).rank

theorem within {s : ℕ} (hs : 0 < s) (n : ℕ) :
    rank hs n ≤ roundRank hs n := by
  suffices aux : ∀ x, ∀ a : Acc (R s) x, ∀ b : Acc (OneY.PairPTO.R s) x, a.rank ≤ b.rank from
    aux (start n) (acc hs n) (round_accessible hs _)
  intro x a
  induction a with
  | intro x h ih =>
    intro b
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨y,p⟩
    have u : OneY.PairPTO.R s y x := SingleRound.normal p
    exact Order.succ_le_iff.mpr ((ih y p (b.inv u)).trans_lt (b.rank_lt_of_rel u))

theorem marked {r z t : ℕ} {D : Scores} (x : Source.Point r)
    (h : (Layout.tab r).Mark x t z D) (a : Acc (R (r+2)) (z+1,D)) :
    typein Source.lt x ≤ a.rank := by
  induction x using (sourceOrder r).wf.induction generalizing D z t with
  | h x ih =>
    apply le_of_forall_lt
    intro o l
    obtain ⟨y,rfl⟩ := typein_surj Source.lt (l.trans (typein_lt_type _ x))
    have j := (typein_lt_typein Source.lt).mp l
    obtain ⟨v,n,E,u,b⟩ := Layout.descend_low h j
    have step : R (r+2) (n+1,E) (z+1,D) := u
    exact (ih y j b (a.inv step)).trans_lt (a.rank_lt_of_rel step)

theorem seven (r : ℕ) :
    kappa r ≤ Order.succ (rank (s:=r+2) (by omega) 7) := by
  apply (kappa_minimal (Source.pair r)).trans
  have top : typein Source.lt (Source.right r) ≤ rank (s:=r+2) (by omega) 7 :=
    marked _ (Layout.tab r).initial (acc (by omega) _)
  apply le_of_forall_lt
  intro o h
  obtain ⟨y,rfl⟩ := typein_surj (@Source.lt r) h
  apply Order.lt_succ_iff.mpr
  rcases Source.right_top y with e|e
  · rw [e];exact top
  exact ((typein_lt_typein Source.lt).mpr e).le.trans top

theorem bound {r m : ℕ} (h : 0<r) (S : OmegaY.PTO.Gap.Aux.Signature 0 r m)
    (Q : Calibration.Presentation)
    (d : OmegaY.PTO.Gap.Aux.Refute (OmegaY.PTO.Gap.Comp.Compact.Reduced.base S)
      (OmegaY.PTO.Gap.Aux.target Q)) :
    Q.otp ≤ Order.succ (rank (s:=r+3) (by omega) 7) :=
  (OmegaY.PTO.Gap.Comp.Compact.Reduced.pair_bound h S Q d).trans (seven _)

#print axioms within
#print axioms seven
#print axioms bound
end OneY.PairPTO.SingleTop
