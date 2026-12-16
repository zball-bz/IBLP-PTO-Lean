import GapNext.LatchToken

/-! The additional guard follows from the original parent search. For a payment in the bottom row the terminal column has low height exactly two. -/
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

open OneY OneY.Numeric Native
open Dormant (prepare)
variable {v t : ZeroY.Expr}
theorem native (sh : Shallow 2 t) (rd : Reads 2 t D) (l : t.values.length = u+1)
    (e : Numeric.Step v t) : ∃ k j E, Bottom D u k j ∧ Events k j u D v.values.length E ∧ Reads 2 v E ∧ Shallow 2 v := by
  obtain ⟨_,N,rfl⟩ := step_iff_nonempty.mp e
  cases g : findBadRoot t.values t.legal u with
  | none =>
    have del : (expand t N).values = t.values.take u := by
      have r : u=t.values.length-1 := by omega
      subst u
      exact expandValues_of_no_parent _ _ N ((findBadRoot_none_iff _ _ _).mp g)
    have p : (expand t N).values.length = u := by rw [del,List.length_take];omega
    refine ⟨1,0,D,fun a => (by omega),by rw [p];exact .stop,?_,sh.expand N⟩
    intro i x y a b m
    rw [p] at m
    have prior : (word (expand t N)).row.AgreesBelow (word t).row u :=
      word_agrees (fun j hj => by rw [del,List.getElem?_take_of_lt hj])
    exact (rd a b (by omega)).trans (score_agrees prior m i).symm
  | some z =>
    obtain ⟨k,j,c⟩ := z
    have b : BadAt (word t) k j u c := (findBadRoot_sound _ _ _ g).2
    have size : (expand t N).values.length = u+Blocks.offset c u N := by
      have r : u=t.values.length-1 := by omega
      subst u
      change (expandValues t.values t.legal N).length = _
      rw [expandValues_of_badRoot _ _ _ g,reconstructedValues_length]
    obtain ⟨E,ev,w⟩ := prepare (D:=D) b (sh.bound (by omega) b)
      (fun {_ _ _} hi py yx => rd hi py (by omega)) N
    refine ⟨k,j,E,?_,by rwa [size],?_,sh.expand N⟩
    · rintro rfl rfl
      rw [rd (by decide : 0<2) le_rfl (by omega : u<t.values.length),scores,score_diag]
      exact congrArg Nat.succ (badAt_height_and_top b).1
    intro i p y hi py hy
    rw [paid_score l b g N hy]
    exact w.visible hi py (size ▸ hy)


theorem Bottom.next (q : Bottom D u k j) (f : Fire D u c k j) :
    Bottom (D.copy c u k j) (u+(u-c)) k j := by
  intro a b
  obtain rfl := a
  obtain rfl := b
  have h := Score.copy_old (D:=D 0) (i:=0) (k:=0) (j:=0) f.lt (le_rfl (a:=u))
  rw [old_of_ge f.lt.le,Score.updated_above le_rfl] at h
  exact h.trans (q rfl rfl)

#print axioms native
end Latch
end Twin
end GapStudy.GapNext.Leaf
