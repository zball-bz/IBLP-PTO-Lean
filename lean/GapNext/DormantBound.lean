import GapNext.DormantBudget

/-! A two-clock bound. The main clock stops on the first unpaid block and restarts at its strict prefix after the isolated residual computation. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Dormant
open OneY OneY.Numeric Native
open GapStudy.GapNext.Dynamic (Point Edge depth)
variable {s h : ℕ} {β τ : Point (s+1)} {v t : ZeroY.Expr}

theorem local_bound {t : GeneratedExpr} (sh : Shallow 2 t.val) (rd : Reads 2 t.val D)
    (g : Barrier h t.val.values.length D) (d : Diagram t.val.values.length (active h D))
    (v : D.Valid 2 t.val.values.length) : rho t ≤ rho (take t h) + unit :=
  (tail_bound sh rd v g (clock d)).trans (add_le_add le_rfl unit_gt.le)

theorem short_bound {t : GeneratedExpr} (sh : Shallow 2 t.val) (rd : Reads 2 t.val D)
    (l : t.val.values.length=u+1) (p : Sleeping (u+1) D)
    (e : Star D (u+1) x y) (z : u ≤ x+2) : rho t ≤ rho (take t x) + unit := by
  have w := p.stem e
  have g : Barrier x t.val.values.length D := by rw [l];exact w.split
  have v : D.Valid 2 t.val.values.length := by rw [l];exact p.valid
  rcases z.lt_or_eq with a|a
  · apply local_bound sh rd g _ v
    rw [l]
    exact near_diagram p (by omega)
  let Q : Near u x y D := ⟨p,e,a⟩
  rcases Nat.eq_zero_or_pos (D 0 y u) with o|o
  · apply local_bound sh rd g _ v
    rw [l]
    exact Q.ready o
  apply from_steps
  intro b step
  have d : Diagram b.val.values.length (active x (scores (word b.val))) := by
    obtain ⟨_,N,r⟩ := step_iff_nonempty.mp step
    rw [←r]
    exact Q.finish sh rd l o N
  have r : Shallow 2 b.val :=
    NativeY.shallow_of_path sh (path_of_strictDescent (.single step))
  have h := tail_bound (t:=b) r (D:=scores (word b.val)) (fun _ _ _ => rfl) (scores_valid _ _ _)
    (barrier_child sh rd v g (by omega) step) (clock d)
  rw [take_step step (by omega)] at h
  exact h.trans_lt (add_lt_add_right unit_gt _)

theorem main {t : GeneratedExpr} (sh : Shallow 2 t.val) (rd : Reads 2 t.val D)
    (z : Sleeping t.val.values.length D) (b : Nonempty (Mark t.val.values.length (blank D) β τ)) :
    rho t ≤ unit * depth τ := by
  induction τ using (show WellFounded ((· < ·) : Point (s+1) → _ → Prop)
      from wellFounded_lt).induction generalizing t D with
  | h τ ih =>
    by_cases l : t.val.values.length=0
    · apply from_steps
      intro v q
      exact False.elim ((step_iff_nonempty.mp q).1 (List.length_eq_zero_iff.mp l))
    let u := t.val.values.length-1
    have e : t.val.values.length = u+1 := by unfold u;omega
    rw [e] at z b
    by_cases a : Far u D
    · apply from_steps
      intro w g
      obtain ⟨k,j,E,q,r,v⟩ := native sh rd e g
      obtain ⟨f,⟨A⟩⟩ := cold q a b
      have p := Nat.lt_succ_self w.val.values.length
      exact (ih _ (A.below p) v r (f.toSleeping.trim p.le) ⟨A.drop p⟩).trans_lt
        ((isNormal_mul_right unit_pos).strictMono (Dynamic.depth_lt (A.below p)))
    obtain ⟨x,y,p,r⟩ := near z a
    obtain ⟨A⟩ := b
    have d := p.lt.trans p.last
    have v : x < t.val.values.length := d.trans_eq e.symm
    have g : (take t x).val.values.length=x := take_length _ v.le
    have h := ih _ (A.below d) (t:=take t x)
      (NativeY.shallow_of_path sh (path_take _ _)) (take_read rd _)
      (by rw [g]; exact z.trim d.le) (by rw [g]; exact ⟨A.drop d⟩)
    have i := Order.succ_le_iff.mpr (Dynamic.depth_lt (A.below d))
    apply (short_bound sh rd e z p r).trans
    exact (add_le_add h le_rfl).trans (by
      rw [←Ordinal.mul_succ]
      exact (isNormal_mul_right unit_pos).monotone i)

theorem bound {t : GeneratedExpr} (sh : Shallow 2 t.val) (rd : Reads 2 t.val D)
    (z : Sleeping t.val.values.length D) : rho t ≤ unit * depth a₃ :=
  main sh rd z (clock (blank_ok z.valid))

#print axioms bound
end Dormant
end GapStudy.GapNext.Leaf

