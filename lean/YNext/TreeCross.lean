import YNext.TreeSeam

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


theorem division (x : ℕ) : (∃ y, x=f y) ∨ c≤x ∧ x<u := by
  rcases lt_or_ge x c with v|v
  · exact .inl ⟨x,(old_lt v).symm⟩
  rcases lt_or_ge x u with t|t
  · exact .inr ⟨v,t⟩
  obtain ⟨z,_,e⟩ := P.tail_pos t
  exact .inl ⟨z,e⟩

omit P in
theorem left_in (h : x<u) : In D x s ↔ In F x s := by rw [In,left_leaf h];rfl

theorem right_in (x) : In D (f x) s ↔ In H x s := by rw [In,P.right_leaf];rfl

theorem shape (t : (D).arrow s x y) :
    x<y ∧ y<(D).width ∧ In D x s ∧ In D y s := by
  rcases lt_or_ge y u with z|z
  · obtain ⟨g,_,v,w⟩ := P.orig.shape ((left z).mp t)
    exact ⟨g,(z.trans P.uw).trans_le (Nat.le_add_right _ _),
      (left_in (g.trans z)).mpr v,(left_in z).mpr w⟩
  obtain ⟨y,h,rfl⟩ := P.tail_pos z
  rcases P.division x with ⟨x,rfl⟩|⟨b₀,x₀⟩
  · obtain ⟨g,l,v,w⟩ := P.edit.carry.target.shape ((P.right _ _).mp t)
    rw [P.edit.width] at l
    exact ⟨old_strict c u g,below l,(P.right_in _).mpr v,(P.right_in _).mpr w⟩
  obtain ⟨r,z₀,eq⟩ := (P.cross b₀ x₀ h).mp t
  obtain ⟨_,_,v,w⟩ := P.orig.shape r
  refine ⟨x₀.trans_le z,?_,(left_in x₀).mpr v,(P.right_in _).mpr ?_⟩
  · rcases eq with rfl|e
    · exact below P.old
    exact below ((P.edit.carry.target.shape e).2.1.trans_eq P.edit.width)
  rcases eq with rfl|e
  · exact (P.same_leaf z₀.le).mpr w
  exact (P.edit.carry.target.shape e).2.2.2

theorem lower (h : (D).arrow s x y) (v : In D x t) (z : t≤s) :
    (D).arrow t x y := by
  rcases lt_or_ge y u with e|e
  · exact (left e).mpr (P.orig.lower ((left e).mp h)
      ((left_in ((P.shape h).1.trans e)).mp v) z)
  obtain ⟨y,g,rfl⟩ := P.tail_pos e
  rcases P.division x with ⟨x,rfl⟩|⟨a,p⟩
  · exact (P.right _ _).mpr (P.edit.carry.target.lower ((P.right _ _).mp h)
      ((P.right_in _).mp v) z)
  obtain ⟨w,l,r⟩ := (P.cross a p g).mp h
  have d := P.orig.lower w ((left_in p).mp v) z
  exact (P.cross a p g).mpr ⟨d,z.trans_lt l,r.imp_right fun q =>
    P.edit.carry.target.lower q ((P.same_leaf (z.trans l.le)).mpr (P.orig.shape d).2.2.2) z⟩

theorem left_corner (p : x< c) (q : (D).arrow s x (f y)) : F.arrow s x y := by
  have b := (P.right x y (s:=s))
  rw [old_lt p,P.edit.earlier p] at b
  exact b.mp q

theorem left_corner_of (p : x< c) (q : F.arrow s x y) : (D).arrow s x (f y) := by
  have b := (P.right x y (s:=s))
  rw [old_lt p,P.edit.earlier p] at b
  exact b.mpr q

#print axioms shape
#print axioms lower

end Align
end
end YNext.TreeBook
