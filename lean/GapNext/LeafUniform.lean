import GapNext.LeafRank

/-! All isolated diagrams, including arbitrary initial heights, fit inside a single
interval of the five-column fair order. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


open GapStudy.GapNext.Dynamic (Point Edge depth)
variable {s : ℕ} {β γ τ : Point (s+1)}
noncomputable section

open TBMS.PTO
open GapStudy.GapNext.Dynamic (original initial_lt initial_edge)
theorem high_enough (h : ClosedAboveOmega (depth β)) :
    Tower.delta ≤ depth β := Tower.least h.1 h.2

theorem ordinal_room (n i : ℕ) : block n * (i:O) < Tower.delta := by
  have m := isPrincipal_mul_omega0_opow_opow Tower.delta
  rw [Tower.fixed,Tower.fixed] at m
  exact m (((isNormal_opow one_lt_omega0).strictMono
    ((natCast_lt_omega0 n).trans Tower.omega_lt)).trans_eq Tower.fixed)
    ((natCast_lt_omega0 i).trans Tower.omega_lt)

def reserve (d : Diagram n D) (h : ClosedAboveOmega (depth β)) : Bank n D (depth β) where
  count _ := n
  value _ y := y
  limit w := w.last
  inc _ _ l := l
  tag _ i := block n * (i:O)
  up _ l _ := (isNormal_mul_right (block_pos n)).strictMono (Nat.cast_lt.mpr l)
  cap _ := (ordinal_room _ _).trans_le (high_enough h)
  room := by
    intro x z
    have q := d.low.diag z
    rw [←Ordinal.mul_succ,Order.succ_eq_add_one,←Nat.cast_add_one,Nat.sub_add_cancel q]
  share _ _ _ := rfl

abbrev anchor : Point 5 := original 1 (by decide)
abbrev bound : Point 5 := original 3 (by decide)

theorem anchor_ok : ClosedAboveOmega (depth anchor) :=
  Dynamic.closure (p:=original 0 (by decide)) (y:=original 2 (by decide))
    (z:=bound) (w:=original 4 (by decide))
    (initial_lt _ _ (by decide) _) (initial_lt _ _ (by decide) _)
    (initial_lt _ _ (by decide) _) (initial_lt _ _ (by decide) _)
    (initial_edge _ _ _ (by decide) (by decide) _)
    (initial_edge _ _ _ (by decide) (by decide) _)

theorem uniform (d : Diagram n D) : Nonempty (Mark n D anchor bound) := by
  obtain ⟨b⟩ := Dynamic.many (q:=anchor) (p:=original 2 (by decide))
    (x:=bound) (y:=original 4 (by decide))
    (initial_lt _ _ (by decide) _) (initial_lt _ _ (by decide) _)
    (initial_edge _ _ _ (by decide) (by decide) _) n
  let f := reserve d anchor_ok
  refine ⟨d,f,b.row,b.above,b.below,b.inc,?_,fun e => b.edge e.lt e.last⟩
  intro x y i p q _ r
  exact Dynamic.weaken (cheap (f.tag_cap (p.trans q) (r.trans (d.low.bound p q)))) (b.edge p q)

theorem strict : depth bound < SpineOrder.rank 7 := by
  letI := Dynamic.order (r:=5) (by decide)
  exact ((typein_lt_typein (@Dynamic.lt 5)).mpr (initial_lt 3 4 (by decide) (by decide))).trans_le
    (Dynamic.original_bound (by decide : 0<5) 4 (by decide))

theorem diagram_bound {t : OneY.Numeric.GeneratedExpr} (sh : Native.Shallow 2 t.val)
    (rd : Native.Reads 2 t.val D) (d : Diagram t.val.values.length D) : rho t ≤ depth bound :=
  native_bound sh rd (uniform d)

#print axioms diagram_bound
#print axioms strict
end
end GapStudy.GapNext.Leaf

