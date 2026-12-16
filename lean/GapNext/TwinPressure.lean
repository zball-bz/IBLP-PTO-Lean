import GapNext.TwinWeights

/-! At a given position keep all children still to its right and those with a positive low contact to the position. Others no longer determine the gap before its price. -/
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

structure Pressure (n : ℕ) (D : Scores) (a x t : ℕ) : Prop where
  star : Star D n a t
  active : x≤t ∨ 0<D 0 t x

theorem Pressure.trim (s : Pressure m D a x t) (l : m≤n) : Pressure n D a x t :=
  ⟨star_mono s.star l,s.active⟩

theorem Pressure.read (s : Pressure n D a x t) (l : x<n) (e : Agree n D E) : Pressure n E a x t := by
  refine ⟨e.star s.star,?_⟩
  rcases le_or_gt x t with g|g
  · exact .inl g
  exact .inr ((s.active.resolve_left g.not_ge).trans_eq (e (by decide) g.le l))

theorem Core.limit (d : Core n D) (a : Pair n D c t u) (b : Pair n D c z u) : t=z := by
  have h {x y} (p : Pair n D c x u) (q : Pair n D c y u) (l : x<y) : False := by
    have e := (d.narrow q.last q.first.lt q.lt q.low).2.2 p.first.lt l
    exact (d.reach l.le q.lt.le q.last.last p.low).ne' e
  exact le_antisymm (not_lt.mp (h b a)) (not_lt.mp (h a b))

namespace Move
variable (H : Move D u c k j)
include H

theorem pivot (w : c≤x) (v : x<u+1) (r : 0<k)
    (s : Pressure (u+(u-c)+1) (D.copy c u k j) c (old c u x) t) :
    Pair (u+1) D c t u := by
  rcases H.high_primary s.star with ⟨l,h⟩|⟨a,_,p,_,_⟩
  · have q : t<old c u x := by rw [old_of_ge w];omega
    exact ⟨h,H.higher r,l,H.across l w v (s.active.resolve_left q.not_ge)⟩
  have := H.lt
  unfold old at p
  split at p <;> omega

omit H in
theorem before (e : Star D (u+1) a t) (f : x<u)
    (g : x≤t ∨ 0<D.copy c u k j 0 t x) : Pressure (u+1) D a x t := by
  rw [Scores.copy,Score.copy_internal f] at g
  exact ⟨e,g⟩

theorem previous (e : Star D (u+1) a t)
    (g : old c u x≤old c u t ∨ 0<D.copy c u k j 0 (old c u t) (old c u x)) :
    Pressure (u+1) D a x t := by
  refine ⟨e,?_⟩
  rcases le_or_gt x t with f|f
  · exact .inl f
  exact .inr ((H.old_live f.le).mp (g.resolve_left (monotone c u f).not_ge))

theorem shifted_target (f : a<c) (e : Star D (u+1) a t) (l : t<u)
    (h : Pressure (u+(u-c)+1) (D.copy c u k j) a (old c u x) t) :
    Pressure (u+1) D a x t := by
  rcases lt_or_ge x c with q|q
  · have s := h.active
    rw [old_of_lt q] at s
    exact before e (q.trans H.lt) s
  rcases lt_or_ge t c with r|r
  · have s := h.active
    rw [←old_of_lt (u:=u) r] at s
    exact H.previous e s
  have p := h.active.resolve_left
    (show ¬old c u x≤t by rw [old_of_ge q];omega)
  obtain ⟨rfl,rfl⟩ := H.forced e f r
  rw [Scores.copy,Score.copy_cross H.lt r l q,Score.seam,
    show Score.cap (D 0) u 0 0 0=0 from rfl,Nat.zero_min,Nat.zero_min] at p
  omega

#print axioms pivot
end Move
end Twin
end GapStudy.GapNext.Leaf
