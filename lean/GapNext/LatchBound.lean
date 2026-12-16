import GapNext.LatchNative

/-! An entire class with isolated four-column exceptions still fits inside the second active point of a six-column fair order. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Twin
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

namespace Latch

noncomputable section

def account (A : Center β) : Book where
  fits n D := Chart n D
  permit D u _ k j := Bottom D u k j
  token := cost β
  limit := depth β+1
  core f := f.d
  bounded f _ s := (cost_cap A f.d s.last).trans_lt (lt_add_of_pos_right _ one_pos)
  cut f _ l := ⟨f.trim l,fun s => cut_cost A f.d l s.last⟩
  transfer f l := ⟨f.read l,fun s => le_antisymm (read_cost A f.d l s.last)
    (read_cost A (f.read l).d l.symm s.last)⟩
  pay f h l := by
    let p : Step _ _ _ _ _ := ⟨h,f,l⟩
    exact ⟨p.next,p.updated A⟩

open OneY OneY.Numeric Native
variable {A : Center β} {γ : Point (s+1)}

theorem ready (w : Events k j u D m E) (q : Bottom D u k j)
    (h : Nonempty (Plan (account A) (u+1) D γ τ)) :
    Bottom E m k j ∧ Nonempty (Plan (account A) (m+1) E γ τ) := by
  induction w with
  | stop => exact ⟨q,h⟩
  | step _ f ih =>
    obtain ⟨b,⟨p⟩⟩ := ih
    let r : Billing (account A) _ _ _ _ _ :=
      ⟨⟨f,(account A).core p.b.fit⟩,b⟩
    obtain ⟨g⟩ := p.reflect r
    exact ⟨b.next f,⟨p.update r g⟩⟩

theorem raw {t : GeneratedExpr} (sh : Shallow 2 t.val) (rd : Reads 2 t.val D)
    (z : Nonempty (Plan (account A) t.val.values.length D γ τ)) : rho t ≤ depth τ := by
  induction τ using (show WellFounded ((· < ·) : Point (s+1) → _ → Prop)
      from wellFounded_lt).induction generalizing t D with
  | h τ ih =>
    apply Dormant.from_steps
    intro w e
    have p := List.length_pos_iff.mpr (step_iff_nonempty.mp e).1
    let u := t.val.values.length-1
    have l : t.val.values.length=u+1 := by unfold u;omega
    obtain ⟨k,j,E,b,q,r,v⟩ := native sh rd l e
    rw [l] at z
    obtain ⟨F⟩ := (ready q b z).2
    have g := Nat.lt_succ_self w.val.values.length
    exact (ih _ (F.below g) v r ⟨F.drop g⟩).trans_lt (Dynamic.depth_lt (F.below g))

open GapStudy.GapNext.Dynamic (original initial_lt)
abbrev first : Point 6 := original 1 (by decide)
abbrev second : Point 6 := original 2 (by decide)

theorem chart_bound {t : GeneratedExpr} (sh : Shallow 2 t.val) (rd : Reads 2 t.val D)
    (d : Chart t.val.values.length D) : rho t < depth second := by
  have A : Center first := center 1 (by decide) (by decide)
  have B : Center second := center 2 (by decide) (by decide)
  have a : (account A).limit<depth second :=
    B.successor (Dynamic.depth_lt (initial_lt _ _ (by decide) _))
  obtain ⟨v,p,t',i,e,r,u,b,h,k⟩ := B.next (B.budget _ a)
  exact (raw sh rd ((account A).uniform d e.le r u k)).trans_lt (Dynamic.depth_lt (b.trans h))

theorem strict : depth second < SpineOrder.rank 8 := by
  letI := Dynamic.order (r:=6) (by decide)
  exact ((typein_lt_typein (@Dynamic.lt 6)).mpr (initial_lt 2 3 (by decide) (by decide))).trans_le
    (Dynamic.original_bound (by decide : 0<6) 3 (by decide))

#print axioms chart_bound
end
end Latch
end Twin
end GapStudy.GapNext.Leaf
