import YNext.TreeBase
import YNext.TreeBridge

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}
open OmegaY.PTO (old old_lt old_ge old_cut old_strict)
open Row (bump)
variable {S T : ℕ}

/-! S is the last physical column. All earlier pairs can be used
at the first two addresses. At the sentinel the first address is
universal, and selected second-address edges will carry the mark. -/
structure Room (F : Frame) (K S : ℕ) : Prop where
  strict : Strict F K
  endAt : S+1=F.width
  two : Two F
  pairs : ∀ ⦃x y⦄, x<y → y<S → F.arrow 2 x y
  sent : ∀ ⦃x⦄, x<S → F.arrow 1 x S

theorem Room.before (p : Room F K S) (q : s≤2)
    (e : In F x s) (l : x<y) (g : y<S) : F.arrow s x y :=
  p.strict.lower (p.pairs l g) e q

namespace Stroke
variable (v₀ : Stroke F G K c u b)
local notation "f" => OmegaY.PTO.old c u

theorem ages (h : c≤x) : u≤f x := by rw [old_ge h];omega

include v₀ in
theorem endAt (v : Room F K S) (q : u<S) : f S+1=G.width := by
  have := v₀.cu
  rw [v₀.size,old_ge (v₀.cu.le.trans q.le),←v.endAt];omega

include v₀ in
theorem two (p : Two F) : Two G := by
  apply v₀.edit.second
  intro x h
  rcases v₀.align.domain h with ⟨l,w⟩|⟨z,w,rfl⟩
  · exact (Align.left_in l).mpr (p w)
  exact (v₀.align.right_in _).mpr (v₀.align.edit.second p w)

include v₀ in
theorem right_small (g : Two F) (t : s≤2) (e : F.arrow s x y) : G.arrow s (f x) (f y) := by
  have v := v₀.align.edit.preserve g t e
  have z : Two (paste F v₀.middle c u b) := by
    intro x h
    rcases v₀.align.domain h with ⟨l,w⟩|⟨z,w,rfl⟩
    · exact (Align.left_in l).mpr (g w)
    exact (v₀.align.right_in _).mpr (v₀.align.edit.second g w)
  exact v₀.edit.preserve z t ((v₀.align.right x y).mpr v)

include v₀ in
theorem cross_small (a : Two F) (l : 2<b) (t : s≤2)
    (g : c≤x) (h : x<u) (v : F.arrow s x u) (w : c=y ∨ F.arrow s c y) :
    G.arrow s x (f y) := by
  have p := w.elim Eq.le (fun e => (v₀.align.orig.shape e).1.le)
  exact (v₀.edit.earlier h).mpr ((v₀.align.cross g h p).mpr ⟨v,t.trans_lt l,
    w.imp_right (fun e => v₀.align.edit.preserve a t e)⟩)

include v₀ in
theorem fits (v : Room F K S) (g : u<S) (h : 2<b) : Room G K (f S) := by
  refine ⟨v₀.target,v₀.endAt v g,v₀.two v.two,?_,?_⟩
  · intro x y p q
    rcases lt_or_ge y u with l|l
    · exact (v₀.left_edge l).mpr (v.pairs p (l.trans g))
    obtain ⟨j,j₀,rfl⟩ := v₀.align.tail_pos l
    have j₁ := (old_strict _ _).lt_iff_lt.mp q
    rcases v₀.align.division x with ⟨i,rfl⟩|⟨a,t⟩
    · exact v₀.right_small v.two le_rfl (v.pairs ((old_strict _ _).lt_iff_lt.mp p) j₁)
    exact v₀.cross_small v.two h le_rfl a t (v.pairs t g)
      (j₀.eq_or_lt.imp_right fun s => v.pairs s j₁)
  intro x l
  rcases v₀.align.division x with ⟨i,rfl⟩|⟨a,t⟩
  · exact v₀.right_small v.two one_two.le (v.sent ((old_strict _ _).lt_iff_lt.mp l))
  exact v₀.cross_small v.two h one_two.le a t
    (v.before one_two.le (v.strict.first (t.trans v₀.uw)) t g)
    (.inr (v.sent (v₀.cu.trans g)))

end Stroke
#print axioms Stroke.fits
end
end YNext.TreeBook
