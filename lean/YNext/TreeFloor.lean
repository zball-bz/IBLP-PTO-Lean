import YNext.TreeGear

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}
open OmegaY.PTO (old old_lt old_ge old_cut old_strict)
open Row (bump)
variable {S T : ℕ}

namespace Stroke
variable (v₀ : Stroke F G K c u b)
local notation "f" => OmegaY.PTO.old c u
include v₀

theorem across (p : Gear F K S x a) (q : Gear F K S c t)
    (m : c≤x) (h : x<u) (e : u<S) (i : Table.InBand K j b)
    (v : c≤y) (t₀ : y<S) : G.arrow a x (f y) := by
  have r := p.full h e
  have low := p.earlier i
  apply (v₀.edit.earlier h).mpr
  refine (v₀.align.cross m h v).mpr ⟨r,low,?_⟩
  rcases v.eq_or_lt with z|z
  · exact .inl z
  have y₀ := (v₀.align.same_leaf low.le).mpr (v₀.align.orig.shape r).2.2.2
  obtain ⟨s,l,w⟩ := v₀.align.rows _ y₀
  have r₀ := (Row.lt_bump _ _).trans_eq (p.prior.bound q.prior)
  have l₀ := q.endAt.maximal l.leaf (l.le.trans_lt r₀)
  exact .inr ((w y).mpr (v₀.align.orig.lower (q.full z t₀) l.leaf l₀))

theorem left_gear (p : Gear F K S x a) (q : Gear F K S c t) (v : Room F K S)
    (h : x<u) (e : u<S) (i : Table.InBand K j b) :
    Gear G K (f S) x a := by
  rcases lt_or_ge x c with g|g
  · exact v₀.earlier_gear p v g e
  have sx : S≤f S := by rw [old_ge (v₀.cu.le.trans e.le)];omega
  have r : Tail G x a K := by
    have eq (s : Row) : In G x s ↔ In F x s := by rw [In,v₀.left_leaf x h];rfl
    exact ⟨(eq _).mpr p.endAt.leaf,fun _ t => p.endAt.stop ((eq _).mp t)⟩
  refine ⟨p.early.trans_le sx,p.prior,p.above,r,p.bounded.trans_eq v₀.limit.symm,?_⟩
  intro y l m
  rcases lt_or_ge y u with d|d
  · exact (v₀.left_edge d).mpr (p.full l (d.trans e))
  obtain ⟨y,c₀,rfl⟩ := v₀.align.tail_pos d
  exact v₀.across p q g h e i c₀ ((old_strict _ _).lt_iff_lt.mp m)

end Stroke

structure Bundle (F : Frame) (K r : ℕ) (a : Row) (t x y : ℕ) (U : Row) : Prop where
  left : t<x
  right : x<y
  band : Table.InBand K r U
  first : F.arrow U t x
  second : F.arrow U t y
  tech : F.arrow a x y

namespace Bundle
variable {U : Row} (w : Bundle F K n a x y z U)
include w

theorem carry (g : Carry F G K) (p : F.arrow a i y) :
    Bundle G K n (g.row i a) (g.col x) (g.col y) (g.col z) (g.row x U) :=
  ⟨g.strict w.left,g.strict w.right,⟨(g.high _ _ _ le_rfl).trans w.band.1,
    fun j h => (g.high _ _ _ h.le).trans (w.band.2 j h)⟩,g.direct w.first,g.direct w.second,
    g.target.lower (g.direct w.tech) (g.target.shape (g.direct p)).2.2.2 (g.aligned p)⟩

theorem initial (p : Stroke F G K c u b) (l : z<u) :
    Bundle G K n a x y z U :=
  ⟨w.left,w.right,w.band,(p.left_edge (w.right.trans l)).mpr w.first,
    (p.left_edge l).mpr w.second,(p.left_edge l).mpr w.tech⟩

end Bundle
#print axioms Stroke.left_gear
#print axioms Bundle.carry
end
end YNext.TreeBook
