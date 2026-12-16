import YNext.TreeProtectBoth

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}
open OmegaY.PTO (old old_lt old_ge old_cut old_strict)
open Row (bump)

/-! One vertical splice and the subsequent horizontal repairs.
All original columns below u retain their complete left copies. -/
structure Stroke (F G : Frame) (K c u : ℕ) (b : Row) where
  middle : Frame
  align : Align F middle K c u b b
  edit : Edits K u (paste F middle c u b) G
  target : Strict G K

theorem activate (p : Strict F K) (z : F.arrow b c u) : ∃ G, Nonempty (Stroke F G K c u b) := by
  obtain ⟨H,⟨a⟩⟩ := Align.prepare p z
  obtain ⟨G,e,q⟩ := a.repair
  exact ⟨G,e.elim fun t => ⟨H,a,t,q⟩⟩

namespace Stroke
variable (p₀ : Stroke F G K c u b)
local notation "f" => OmegaY.PTO.old c u

def copy : Carry F G K := p₀.align.copy.trans p₀.edit.carry

def change : Readdress F G K F.width := p₀.copy.change p₀.align.orig p₀.target

include p₀

theorem cu : c<u := p₀.align.cu
theorem uw : u<F.width := p₀.align.uw
theorem size : G.width=F.width+(u-c) := p₀.edit.width
theorem width : F.width≤G.width := by rw [p₀.size];omega
theorem limit : G.limit=F.limit := p₀.copy.limit
theorem col (x) : p₀.copy.col x=f x := (p₀.edit.columns _).trans (p₀.align.col _)

def left (x : Fin F.width) : Fin G.width := ⟨x.val,x.isLt.trans_le p₀.width⟩
def joint : Fin G.width := ⟨u,p₀.uw.trans_le p₀.width⟩

theorem right_index (x : Fin F.width) : (p₀.change.col x).val=f x.val := p₀.col _
theorem root (x : Fin F.width) (h : x.val=c) : p₀.change.col x=p₀.joint := by
  exact Fin.ext ((p₀.col x).trans ((congrArg f h).trans (old_cut p₀.cu)))

theorem static (e : x< c) (s : Row) : p₀.copy.row x s=s := by
  change p₀.edit.carry.row (p₀.align.copy.col x) (p₀.align.copy.row x s)=_
  rw [p₀.align.constant x e,p₀.align.col,old_lt e,p₀.edit.reset (e.trans p₀.cu)]

theorem earlier (e : x< c) : G.arrow s x y ↔ (paste F p₀.middle c u b).arrow s x y :=
  p₀.edit.earlier (e.trans p₀.cu)

theorem left_leaf (x : ℕ) (h : x<u) : G.leaves x=F.leaves x :=
  (p₀.edit.same h).trans (Align.left_leaf h)

theorem left_edge (v : y<u) : G.arrow s x y ↔ F.arrow s x y := by
  by_cases h : x<u
  · exact (p₀.edit.earlier h).trans (Align.left v)
  exact iff_of_false (fun e => h ((p₀.target.shape e).1.trans v)) fun e =>
    h ((p₀.align.orig.shape e).1.trans v)

theorem left_path {α : Row} {x y : Fin F.width} (e : Path F α x y) (h : y.val<u) :
    Path G α (p₀.left x) (p₀.left y) := by
  have l := (Fin.lt_def.mp (e.lt p₀.align.orig.toOrdered)).trans h
  have same (a) : Occurs G (p₀.left x) a ↔ Occurs F x a := by
    unfold Occurs left;dsimp only;rw [p₀.left_leaf _ l]
  obtain ⟨t,d,w,r⟩ := e.src
  exact ⟨p₀.target.full,⟨t,d,(same _).mpr w,r⟩,e.low.trans_eq p₀.limit.symm,
    fun b m l' => (p₀.left_edge h).mpr (e.each _ ((same _).mp m) l')⟩

end Stroke
#print axioms activate
#print axioms Stroke.left_path
end
end YNext.TreeBook
