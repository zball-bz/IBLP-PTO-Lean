import GapNext.DormantBarrier

/-! A bound for the contribution of a detached tail of a generated expression.
Unobserved high edges of the prefix need no ledger during the tail computation. -/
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

def take (t : GeneratedExpr) (h : ℕ) : GeneratedExpr :=
  ⟨t.val.take h,by obtain ⟨n,p⟩ := t.property; exact ⟨n,p.trans (path_take _ _)⟩⟩

theorem take_length (t : GeneratedExpr) (l : h ≤ t.val.values.length) :
    (take t h).val.values.length=h :=
  (List.length_take).trans (min_eq_left l)

theorem take_same (t : GeneratedExpr) (l : t.val.values.length≤h) : take t h=t :=
  Subtype.ext (ZeroY.Expr.ext (List.take_of_length_le l))

theorem take_step {t v : GeneratedExpr} (w : Step v.val t.val)
    (l : h < t.val.values.length) : take v h=take t h := by
  have p : v.val.values.take (t.val.values.length-1) = t.val.values.take (t.val.values.length-1) := by
    obtain ⟨_,n,e⟩ := step_iff_nonempty.mp w
    rw [←e]
    exact expandValues_take _ _ n
  apply Subtype.ext
  apply ZeroY.Expr.ext
  have a := congrArg (List.take h) p
  rw [List.take_take,List.take_take,Nat.min_eq_left (by omega)] at a
  exact a

theorem take_read {t : GeneratedExpr} (rd : Reads 2 t.val D) (h : ℕ) :
    Reads 2 (take t h).val D := by
  intro i x y a b z
  change y < (t.val.values.take h).length at z
  rw [List.length_take] at z
  have p : (word (t.val.take h)).row.AgreesBelow (word t.val).row h :=
    word_agrees (fun _ l => List.getElem?_take_of_lt l)
  exact (rd a b (by omega)).trans (score_agrees p (by omega : y<h) i).symm

theorem from_steps {t : GeneratedExpr} {a : O}
    (h : ∀ v : GeneratedExpr, Step v.val t.val → rho v < a) : rho t ≤ a := by
  apply le_of_forall_lt
  intro o l
  obtain ⟨v,rfl,d⟩ := below_rho l
  rcases (path_of_strictDescent d).eq_or_first_step with e|⟨w,q,g⟩
  · exact (l.ne (congrArg rho (Subtype.ext e))).elim
  obtain ⟨n,j⟩ := t.property
  let y : GeneratedExpr := ⟨w,n,j.trans (path_of_strictDescent (.single q))⟩
  exact (rho_le_of_path v y g).trans_lt (h y q)

theorem tail_bound {t : GeneratedExpr} (sh : Shallow 2 t.val)
    (rd : Reads 2 t.val D) (p : D.Valid 2 t.val.values.length)
    (q : Barrier h t.val.values.length D)
    (b : Nonempty (Mark t.val.values.length (active h D) β τ)) :
    rho t ≤ rho (take t h) + depth τ := by
  induction t using generatedOrder.wf.induction generalizing D τ with
  | h t ih =>
    by_cases z : t.val.values.length≤h
    · rw [take_same _ z]
      exact le_self_add
    have l := not_le.mp z
    let u := t.val.values.length-1
    have s : t.val.values.length = u+1 := by unfold u;omega
    rw [s] at p q b
    apply from_steps
    intro w e
    obtain ⟨k,j,E,a,r,y⟩ := native sh rd s e
    obtain ⟨v,g,m,⟨C⟩⟩ := hot a p q (by omega) b
    have f := Nat.lt_succ_self w.val.values.length
    have t₀ : GeneratedLt w t :=
      (generated_exprLt_iff OneYTruth.WellOrdering.expansion_wellFounded w t).mpr (.single e)
    have d := ih w t₀ y r (valid_trim g f.le) (m.trim f.le) ⟨C.drop f⟩
    rw [take_step e l] at d
    exact d.trans_lt (add_lt_add_right
      ((typein_lt_typein (α:=Point (_+1)) (· < ·)).mpr (C.below f)) _)

#print axioms tail_bound
end Dormant
end GapStudy.GapNext.Leaf

