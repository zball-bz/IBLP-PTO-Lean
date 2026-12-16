import YNext.TreeCross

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


theorem compose (v : (D).arrow s x y) (w : (D).arrow s y z) : (D).arrow s x z := by
  have p := (P.shape v).1
  have q := (P.shape w).1
  rcases lt_or_ge z u with e|e
  · exact (left e).mpr (P.orig.chain ((left (q.trans e)).mp v) ((left e).mp w))
  obtain ⟨z,h,rfl⟩ := P.tail_pos e
  rcases P.division y with ⟨y,rfl⟩|⟨t,l⟩
  · have r := (P.right _ _).mp w
    rcases P.division x with ⟨x,rfl⟩|⟨i,j⟩
    · exact (P.right _ _).mpr (P.edit.carry.target.chain ((P.right _ _).mp v) r)
    have b : c≤y := by
      by_contra! b
      rw [old_lt b] at p
      exact b.not_ge (i.trans p.le)
    obtain ⟨a,d,m⟩ := (P.cross i j b).mp v
    refine (P.cross i j h).mpr ⟨a,d,.inr ?_⟩
    exact m.elim (by rintro rfl;exact r) fun g => P.edit.carry.target.chain g r
  obtain ⟨m,a,d⟩ := (P.cross t l h).mp w
  have r := P.orig.chain ((left l).mp v) m
  rcases lt_or_ge x c with k|k
  · have g := (P.at_base a.le k).mpr r
    refine P.left_corner_of k ?_
    rcases d with rfl|d
    · exact g
    have y := P.edit.carry.target.chain ((P.edit.earlier k).mpr g) d
    exact (P.edit.earlier k).mp y
  exact (P.cross k (p.trans l) h).mpr ⟨r,a,d⟩

theorem lift_barrier (h : c≤y) (r : F.arrow t y u) (low : t<b)
    (v : Select F c t a) (q : Blocked (F.leaves y) t s) :
    Blocked (F.leaves c) a s := by
  rcases h.eq_or_lt with rfl|l
  · exact fun _ e g => q _ e (v.maximal _ e g)
  have e := P.orig.lower P.edge v.leaf (v.le.trans low.le)
  have x := (P.orig.common e r l (.prior v.le)).1
  intro w m g
  obtain ⟨d,_,k⟩ := P.orig.follow P.old v.leaf
  have j := k.stop m g
  have p := j.trans_lt (P.orig.bounded P.old m)
  have y := k.next.resolve_right p.ne
  exact (q _ (P.orig.grows x p) (v.maximal _ y (Row.lt_bump _ _))).trans_le j

theorem corner (e : x< c) (v : c≤y) (h : F.arrow s x z) (r : F.arrow t y u)
    (l : t<b) (g : c=z ∨ H.arrow t c z) (q : Blocked (F.leaves y) t s) :
    F.arrow s x y ∧ F.arrow s y u ∧ s<b ∧ (c=z ∨ H.arrow s c z) := by
  have a : F.arrow s x c ∧ (c=z ∨ H.arrow s c z) := by
    rcases g with rfl|f₀
    · exact ⟨h,.inl rfl⟩
    obtain ⟨w,p,m⟩ := P.rows _ (P.edit.carry.target.shape f₀).2.2.1
    have j := P.orig.common h ((m _).mp f₀) e (P.lift_barrier v r l p q)
    exact ⟨j.1,.inr ((P.past (P.orig.shape j.2).2.2.1).mpr j.2)⟩
  have w := P.after v r l s q
  have b := P.orig.common ((P.at_base w.le e).mp a.1) r (e.trans_le v) q
  exact ⟨b.1,b.2,w,a.2⟩

#print axioms corner
#print axioms compose

end Align
end
end YNext.TreeBook
