import YNext.TreeGlue

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}
open OmegaY.PTO (old old_lt old_ge old_cut old_strict)
open Row (bump)
namespace Align
variable (P : Align F H K c u b b)
local notation "D" => paste F H c u b
local notation "f" => OmegaY.PTO.old c u
include P


/-! Protection on both sides of the splice. The difficult left
case uses the target obligations that were carried throughout the
alignment, including a successor inserted strictly inside a gap. -/

theorem strict_left (l : x<u) : Full D x := by
  intro y s d a p
  rw [In,left_leaf l]
  exact P.orig.grows ((left l).mp a) p

theorem right_kept (t : Saved H x s d) : Saved D (f x) s d := by
  refine ⟨⟨(P.right_in _).mpr t.leaf,fun _ h => t.stop ((P.right_in _).mp h)⟩,?_⟩
  intro y e p
  rcases lt_or_ge y u with l|l
  · exact P.strict_left l e p
  obtain ⟨y,_,rfl⟩ := P.tail_pos l
  exact (P.right_in _).mpr (t.ready ((P.right x y).mp e) (p.trans_eq P.edit.carry.limit.symm))

theorem left_kept (l : x<u) (t : Saved F x s d) : Saved D x s d := by
  refine ⟨⟨(left_in l).mpr t.leaf,fun _ h => t.stop ((left_in l).mp h)⟩,?_⟩
  intro y e p
  rcases lt_or_ge y u with r|r
  · exact P.strict_left r e p
  obtain ⟨y,w,rfl⟩ := P.tail_pos r
  apply (P.right_in _).mpr
  have m : bump s d<H.limit := p.trans_eq P.edit.carry.limit.symm
  rcases lt_or_ge x c with h|h
  · have a := P.edit.carry.keep (l.trans P.uw) t
    rw [P.edit.columns,P.edit.reset h] at a
    exact a.ready ((P.edit.earlier h).mpr (P.left_corner h e)) m
  obtain ⟨v,q,y₀⟩ := (P.cross h l w).mp e
  have z := t.ready v p
  rcases y₀ with rfl|u₀
  · exact (P.same_leaf (P.boundary h v q t.toTail)).mpr z
  exact P.paid u₀ m (.inr z)

def right_copy : Carry H D K where
  source := P.edit.carry.target
  target := P.sound
  col := f
  row _ := id
  strict := old_strict _ _
  below _ p := below (p.trans_eq P.edit.width)
  limit := P.edit.carry.limit.symm
  leaf _ _ _ h := (P.right_in _).mpr h
  shape _ := strictMono_id
  later _ _ := le_rfl
  high _ _ _ _ := rfl
  space _ _ _ p := p.trans_eq P.edit.carry.limit
  direct _ _ _ t := (P.right _ _).mpr t
  aligned _ _ _ _ := le_rfl
  keep _ _ _ _ t := P.right_kept t
  agree _ _ _ _ _ _ _ _ h := h

def copy : Carry F D K :=
  P.edit.carry.trans P.right_copy

theorem col (x : ℕ) : P.copy.col x=f x :=
  congrArg (OmegaY.PTO.old c u) (P.edit.columns x)

theorem constant (x : ℕ) (p : x< c) (s : Row) : P.copy.row x s=s :=
  P.edit.reset p s

theorem fixed : ∀ x, x< c → ∀ s, P.copy.row x s=s := fun _ h _ => P.constant _ h _

theorem repair : ∃ G, Nonempty (Edits K u D G) ∧ Strict G K :=
  normalize P.sound u (fun _ l => P.strict_left l)

#print axioms right_kept
#print axioms left_kept
#print axioms repair

end Align
end
end YNext.TreeBook
