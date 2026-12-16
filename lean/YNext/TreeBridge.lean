import YNext.TreeStroke
import YNext.TicketRowReport

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}
open OmegaY.PTO (old old_lt old_ge old_cut old_strict)
open Row (bump)
namespace Stroke
variable (p₀ : Stroke F G K c u b)
local notation "f" => OmegaY.PTO.old c u
include p₀


omit p₀ in
theorem below_one {a b : Row} (g : a<bump b 0) : a≤b := by
  by_contra! t
  have h := Row.jump_eq_zero.mp (Nat.eq_zero_of_le_zero (Row.jump_le_of_lt_bump t.le g))
  exact t.ne h

theorem cross_root (v : x<u) (g : F.arrow s x u) (p : s<b) :
    G.arrow s x u := by
  rw [p₀.edit.earlier v]
  apply (congrArg ((paste F p₀.middle c u b).arrow s x) (old_cut p₀.cu)).mp
  rcases lt_or_ge x c with n|n
  · exact p₀.align.left_corner_of n ((p₀.align.at_base p.le n).mpr g)
  exact (p₀.align.cross n v le_rfl).mpr ⟨g,p,.inl rfl⟩

def junction {x y : Fin F.width} (_h : x.val=c) (e : y.val=u) :
    Junction F G (bump b 0) x y := by
  refine ⟨p₀.align.orig.full,p₀.target.full,p₀.joint,e.symm,?_⟩
  intro α z q p
  have z₀ := (Fin.lt_def.mp (p.lt p₀.align.orig.toOrdered)).trans_eq e
  have same (a) : Occurs G (p₀.left z) a ↔ Occurs F z a := by
    unfold Occurs left;dsimp only;rw [p₀.left_leaf _ z₀]
  obtain ⟨s,i,v,g⟩ := p.src
  refine ⟨p₀.left z,rfl,p₀.target.full,⟨s,i,(same _).mpr v,g⟩,
    p.low.trans_eq p₀.limit.symm,?_⟩
  intro t m t₀
  exact p₀.cross_root z₀ (e ▸ p.each _ ((same _).mp m) t₀) (t₀.trans_le (below_one q))

theorem left_peak {x : Fin F.width} (e : Peak F d x a) (h : x.val<u) :
    Peak G d (p₀.left x) a := by
  have same (t) : Occurs G (p₀.left x) t ↔ Occurs F x t := by
    unfold Occurs left;dsimp only;rw [p₀.left_leaf _ h]
  exact ⟨(same _).mpr e.occurs,fun b w => e.max _ ((same _).mp w)⟩

theorem left_cover {x y : Fin F.width} (e : Covers F d a x y) (h : y.val<u) :
    Covers G d a (p₀.left x) (p₀.left y) := by
  have q : x.val≤y.val :=
    e.leg.elim (fun t => (congrArg Fin.val t).le) (fun p => (Fin.lt_def.mp
      (p.lt p₀.align.orig.toOrdered)).le)
  exact ⟨p₀.left_peak e.peak (q.trans_lt h),e.leg.imp (congrArg p₀.left)
    (fun t => p₀.left_path t h)⟩

theorem stationary {x : Fin F.width} (e : x.val< c) : p₀.change.Unchanged x :=
  fun a _ => p₀.static e a

theorem old_left {x : Fin F.width} (e : x.val< c) : p₀.change.col x=p₀.left x :=
  Fin.ext ((p₀.col _).trans (old_lt e))

theorem new_roots {x : Fin F.width} (l : c≤x.val) : u≤(p₀.change.col x).val :=
  (p₀.align.ahead l).trans_eq (p₀.col _).symm

#print axioms junction
#print axioms left_cover

end Stroke
end
end YNext.TreeBook
