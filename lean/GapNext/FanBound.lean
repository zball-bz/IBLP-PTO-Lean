import GapNext.FanStep

/-! Every separated table gives a direct bound on its native 1-Y expression, independent of its width and all later heights. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Fan
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

open OneY OneY.Numeric Native
noncomputable section

theorem raw {t : GeneratedExpr} (sh : Shallow 2 t.val) (rd : Reads 2 t.val D)
    (z : Nonempty (Plan t.val.values.length D β τ)) : rho t ≤ depth τ := by
  induction τ using (show WellFounded ((· < ·) : Point (s+1) → _ → Prop)
      from wellFounded_lt).induction generalizing t D with
  | h τ ih =>
    apply Dormant.from_steps
    intro w e
    have p := List.length_pos_iff.mpr (step_iff_nonempty.mp e).1
    let u := t.val.values.length-1
    have l : t.val.values.length=u+1 := by unfold u;omega
    obtain ⟨k,j,E,q,r,v⟩ := Dormant.native sh rd l e
    rw [l] at z
    obtain ⟨A⟩ := Plan.ready q z
    have g := Nat.lt_succ_self w.val.values.length
    exact (ih _ (A.below g) v r ⟨A.drop g⟩).trans_lt (Dynamic.depth_lt (A.below g))

def reserve (d : Separated n D) : Account n D (depth anchor) where
  d := d
  tag _ i := ω * (i:O)
  up _ e _ := (isNormal_mul_right omega0_pos).strictMono (Nat.cast_lt.mpr e)
  cap _ := by
    have h (i : ℕ) := (ordinal_room 1 i).trans_le (high_enough anchor_ok)
    simpa only [block,Nat.cast_one,opow_one] using h _
  carry _ _ _ := le_rfl
  same _ _ _ _ := rfl
  room := by
    intro a x e _
    have q := d.low.diag (e.le.trans_lt e.valid)
    rw [←Ordinal.mul_succ,Order.succ_eq_add_one,←Nat.cast_add_one,Nat.sub_add_cancel q]

open GapStudy.GapNext.Dynamic (original initial_lt initial_edge)
theorem uniform (d : Separated n D) : Nonempty (Plan n D anchor bound) := by
  obtain ⟨b⟩ := Dynamic.many (q:=anchor) (p:=original 2 (by decide))
    (x:=bound) (y:=original 4 (by decide))
    (initial_lt _ _ (by decide) _) (initial_lt _ _ (by decide) _)
    (initial_edge _ _ _ (by decide) (by decide) _) n
  let f := reserve d
  exact ⟨f,b.row,b.above,b.below,b.inc,
    fun p q _ e => Dynamic.weaken
      (cheap (f.tag_cap (p.trans q) (e.trans (d.low.bound p q)))) (b.edge p q),
    fun e => b.edge e.lt e.last⟩

theorem rank_bound {t : GeneratedExpr} (sh : Shallow 2 t.val) (rd : Reads 2 t.val D)
    (z : Separated t.val.values.length D) : rho t ≤ depth bound := raw sh rd (uniform z)

#print axioms rank_bound
end
end Fan
end GapStudy.GapNext.Leaf

