import YNext.Blue

/-! Conditions forcing zero width change, also for rows whose marks
are unspecified. The pivot of the first new row is always the image
of the old pivot, even after nontrivial growth. -/
namespace YNext.Exact
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {k : Block} {x y z u v : ℕ}
variable (h : AtBlock k)
include h

theorem fixed_width (l : v<k.A) : width k v=0 := by
  have m : k.A≤k.P := h.ctrl.minimum
  have n : k.P<k.X.length := h.room
  rcases Nat.eq_zero_or_pos v with rfl|a
  · rw [width,h.old _ l];rfl
  have g := (Regular.of_path h.std (i:=v) ⟨a,by omega⟩).father
  have e := g.initial (List.dropLast_prefix _) (by rw [List.length_dropLast];omega)
  rw [width,h.old _ l,h.old _ (g.lt.trans l),(e.lift h.retained).inner]
  rfl

theorem rate (lo : k.P≤v) (hi : v<k.X.length)
    (f : (k.row v).count≤2 ∨ (k.row v).pivot<k.A ∨ width k (k.row v).pivot=0) :
    width k v=0 := by
  rcases Nat.lt_or_ge 2 (k.row v).count with a|b
  · rw [propagate h lo hi (by omega)]
    exact (f.resolve_left a.not_ge).elim (fixed_width h) id
  exact thin_width h lo hi b

theorem forward_pivot (lo : k.P≤v) (hi : v<k.X.length) :
    (line (out k) (k.φ v)).pivot=k.φ (k.row v).pivot := by
  have p := h.hits hi v lo le_rfl
  rw [out,←h.finish]
  have f := h.lookup (i:=v) (v:=k.X.length-1) lo (Nat.zero_le _) (by omega)
  exact (congrArg Line.pivot f).trans (p.piv 0 (Nat.zero_le _))

theorem forward_thin (lo : k.P≤v) (hi : v<k.X.length) (e : (k.row v).count≤2) :
    (line (out k) (k.φ v)).count≤2 := by
  have w := (h.trivial_row lo hi e).2
  have q : (k.full v).count=(k.row v).count := w ▸ (h.mapped lo hi).count
  rw [h.foundation lo hi]
  rcases Nat.eq_or_lt_of_le (h.full_row lo hi).1.pos with l|l
  · have a : k.pad v=[] := by rw [Block.padEq,IBLP.gap,if_pos (Or.inl l.symm)]
    rw [a,nativeEmpty,q];exact e
  rw [(h.actual_family lo hi l).count (Nat.zero_le _),q,Nat.add_zero]
  exact e

theorem fixed_track {f : ℕ→ℕ} {n : ℕ} (a : Track k.X f n) (l : f n<k.A) :
    YNext.Band.Stretch k f f 1 0 n := by
  have m : k.A≤k.P := h.ctrl.minimum
  have v : k.P<k.X.length := h.room
  refine ⟨by decide,?_,?_⟩
  · rw [Band.lift_nil]
    exact (a.trim (List.dropLast_prefix _) (by rw [List.length_dropLast];omega)).extend h.retained
  intro i b
  rw [Band.lift_nil,h.old _ ((a.le b le_rfl).trans_lt l)]

end YNext.Exact
