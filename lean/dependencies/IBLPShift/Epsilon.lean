import IBLPShift.Arithmetic
import Mathlib.SetTheory.Ordinal.Principal

/-! Appending the single row [0,1,N+1] of period one gives the first
epsilon number strictly above the original initial segment. -/
namespace IBLP.Shift
open WF030 Ordinal OneY.PairPTO
open scoped Ordinal
noncomputable section

abbrev after (X : Diagram) := X++[⟨1,[0,1,X.length+1],[]⟩]

theorem prod_bound {a x : Ordinal.{0}} (h : x<epsilonAbove a) :
    a*ω^x<epsilonAbove a := by
  have c := epsilonAbove_lt a
  have p := isPrincipal_add_omega0_opow (epsilonAbove a)
  rw [epsilonAbove_fixed] at p
  have z := p c h
  have b : a≤ω^a := (isNormal_opow one_lt_omega0).strictMono.le_apply
  calc
    _ ≤ (ω^a)*(ω^x) := mul_le_mul_left b _
    _ = ω^(a+x) := (opow_add ..).symm
    _ < ω^(epsilonAbove a) := (isNormal_opow one_lt_omega0).strictMono z
    _ = _ := epsilonAbove_fixed _

namespace Link
variable (s : Link)

theorem rep_lift (u : s.base=1) (g : Sound (extra s.first s.base))
    (h : Clean s.first) (n : Nat) :
    R (s.rep (n+2)) = R s.first * ω ^ R (s.rep (n+1)) :=
  s.lift_rank u h (s.rep_sound (by omega) g h n) (s.rep_rows h _).2
    (s.rep_sound (by omega) g h (n+1))

theorem epsilon (u : s.base=1) (g : Sound (extra s.first s.base))
    (h : Clean s.first) :
    R (extra s.first s.base)=epsilonAbove (R s.first) := by
  have po : 0<R s.first :=
    rank_pos (g.prefix (List.prefix_append _ _))
      (List.ne_nil_of_length_pos (by have:=s.bound;omega))
  have sup : R (extra s.first s.base) = ⨆ n : ℕ, R (s.rep (n+2)) := by
    rw [expand_lim g (by simp)]
    exact iSup_congr fun n => congrArg R (s.full_extra (by omega) g h n)
  have v : R s.first < R (extra s.first s.base) := by
    apply proper_lt g (List.prefix_append _ _)
    exact fun e => by have a := congrArg List.length e;rw [extra_length] at a;omega
  apply le_antisymm
  · have w (n : Nat) : R (s.rep (n+1)) < epsilonAbove (R s.first) := by
      induction n with
      | zero =>
        rw [rep_next,show s.rep 0=[] by rfl,join_empty]
        exact epsilonAbove_lt _
      | succ n ih =>
        rw [s.rep_lift u g h n]
        exact prod_bound ih
    rw [sup]
    exact Ordinal.iSup_le_iff.mpr fun n => (w (n+1)).le
  apply epsilonAbove_le v
  refine le_antisymm ?_ (isNormal_opow one_lt_omega0).strictMono.le_apply
  conv => lhs; rw [sup,(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le_iff.mpr
  intro n
  have t := step_lt g (Y:=op (extra s.first s.base) (n+1+2))
    ⟨by simp [extra],n+1+2,rfl⟩
  rw [s.full_extra (by omega) g h,s.rep_lift u g h (n+1)] at t
  exact (Ordinal.le_mul_right _ po).trans t.le

end Link

theorem after_eq {X : Diagram} (ne : X≠[]) (p : Path IBLP.D (after X)) :
    R (after X)=epsilonAbove (R X) := by
  have q := p.trans (Path.append X _)
  let s : Link := ⟨X,1,List.length_pos_iff.mpr ne,(sound030.ofPath q).rows⟩
  exact s.epsilon rfl (sound030.ofPath p) (clean q)

theorem standard_after {X : Diagram} (ne : X≠[]) (p : Path IBLP.D (after X)) :
    @type _ (priorTo (after X)) (order_below p) =
      epsilonAbove (@type _ (priorTo X) (order_below (p.trans (Path.append X _)))) := by
  rw [strict_rank p,strict_rank (p.trans (Path.append X _)),after_eq ne p]

end
#print axioms after_eq
#print axioms standard_after
end IBLP.Shift
