import GapNext.DormantDebt
import GapNext.DynamicPower

/-! Both clocks use the same fixed eight-column fair order. Two further applications of the power estimate cover their ordinal product. -/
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

open GapStudy.GapNext.Dynamic (original initial_lt initial_edge)
noncomputable section
abbrev a₁ : Point 8 := original 1 (by decide)
abbrev a₃ : Point 8 := original 3 (by decide)
abbrev a₄ : Point 8 := original 4 (by decide)
abbrev a₅ : Point 8 := original 5 (by decide)
abbrev a₆ : Point 8 := original 6 (by decide)
def unit : O := depth a₃ + 1

theorem clock (d : Diagram n D) : Nonempty (Mark n D a₁ a₃) := by
  have r : TBMS.PTO.ClosedAboveOmega (depth a₁) :=
    GapStudy.GapNext.Dynamic.closure (p:=original 0 (by decide)) (y:=original 2 (by decide))
      (z:=a₃) (w:=a₄)
      (initial_lt _ _ (by decide) _) (initial_lt _ _ (by decide) _)
      (initial_lt _ _ (by decide) _) (initial_lt _ _ (by decide) _)
      (initial_edge _ _ _ (by decide) (by decide) _)
      (initial_edge _ _ _ (by decide) (by decide) _)
  obtain ⟨b⟩ := GapStudy.GapNext.Dynamic.many (q:=a₁) (p:=original 2 (by decide))
    (x:=a₃) (y:=a₄)
    (initial_lt _ _ (by decide) _) (initial_lt _ _ (by decide) _)
    (initial_edge _ _ _ (by decide) (by decide) _) n
  let f := reserve d r
  exact ⟨d,f,b.row,b.above,b.below,b.inc,
    fun p q _ e => GapStudy.GapNext.Dynamic.weaken
      (cheap (f.tag_cap (p.trans q) (e.trans (d.low.bound p q)))) (b.edge p q),
    fun e => b.edge e.lt e.last⟩

theorem unit_gt : depth a₃ < unit := by
  rw [unit,←Order.succ_eq_add_one]
  exact Order.lt_succ _

theorem unit_pos : 0 < unit := (show 0≤depth a₃ from bot_le).trans_lt unit_gt

theorem budget : unit * depth a₃ < SpineOrder.rank 10 := by
  have l : depth a₃ < depth a₄ :=
    Dynamic.depth_lt (initial_lt 3 4 (by decide) (by decide))
  have u : depth a₃ < ω^depth a₄ :=
    l.trans_le (isNormal_opow one_lt_omega0).strictMono.le_apply
  have g : unit < ω^(ω^depth a₄) := by
    have j := u.trans_le (isNormal_opow one_lt_omega0).strictMono.le_apply
    have h : 0 < depth a₃ :=
      (show 0≤depth a₁ from bot_le).trans_lt
        (Dynamic.depth_lt (initial_lt 1 3 (by decide) (by decide)))
    exact isPrincipal_add_omega0_opow _ j (one_lt_opow.mpr
      ⟨one_lt_omega0,(h.trans u).ne'⟩)
  have t := isPrincipal_mul_omega0_opow_opow (depth a₄) g (unit_gt.trans g)
  have q : ω^depth a₄ ≤ depth a₅ :=
    Dynamic.power (initial_edge 4 5 6 (by decide) (by decide) (by decide))
      (initial_lt _ _ (by decide) _)
  have z : ω^depth a₅ ≤ depth a₆ :=
    Dynamic.power (initial_edge 5 6 7 (by decide) (by decide) (by decide))
      (initial_lt _ _ (by decide) _)
  letI := Dynamic.order (r:=8) (by decide)
  exact t.trans_le (((isNormal_opow one_lt_omega0).monotone q).trans
    (z.trans (Dynamic.original_bound (by decide : 0<8) 6 (by decide))))

#print axioms budget
end
end Dormant
end GapStudy.GapNext.Leaf

