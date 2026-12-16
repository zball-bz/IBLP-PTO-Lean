import Station.Seam

namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
open YNext.Band (Face)
variable {m s t c i j n u v w x y d : ℕ} {B E : Book} {k : Block} {f F : Fn}

theorem increasing_cells {x y : ℕ} (e : i<j) (l : x≤m+1) :
    cell m i x < cell m j y := (slot_lt e l).trans (wall_lt ..)

theorem shift_after (r : ∀ j, c≤j → F j=j+d) (h : wall m c≤x) :
    span m F x=x+reach m d := by
  obtain ⟨j,t,l,rfl⟩ := covers (m:=m) ((wall_pos ..).trans h)
  have y : c≤j := by
    by_contra! u
    have p := wall_mono (m:=m) (show j+1≤c from u)
    rw [wall_next] at p;omega
  rw [span_at _ _ _ l,r _ y,wall_shift]
  omega

theorem forward_count (h : AtBlock k) (lo : k.P ≤ x) (hi : x<k.X.length)
    (a : 2 < (k.row x).count) : 2 < (line (out k) (k.φ x)).count := by
  have l : 1<(k.row x).period := by
    have e := (h.source lo hi.le).sh.pos
    exact lt_of_le_of_ne e (fun v => a.not_ge ((h.source lo hi.le).kind.1 v.symm))
  have p := h.complex lo hi l
  have z := h.actual_family lo hi (h.compatible p).largeOut
  rw [h.foundation lo hi,z.count (Nat.zero_le _),Nat.add_zero]
  have b := h.compatible p
  exact a.trans_le ((h.mapped lo hi).count.symm.trans_le b.count)

namespace Seam
variable (a : Seam m B E u v c s n d F k)
local notation "M" => glued m B E u v c s n d F k
include a

theorem top_shift (l : c ≤ i) : top m (F i)=top m i + reach m d := by rw [a.tail _ l];exact cell_shift ..
theorem peak_shift (l : c ≤ i) : peak m (F i)=peak m i + reach m d := by rw [a.tail _ l];exact cell_shift ..

theorem point (h : wall m c ≤ x) : (M v).atN (x+reach m d)=k.φ ((B u).atN x) := by
  rw [←shift_after a.tail h,a.send]

theorem hit (i : ℕ) (e : t≤m+1) : (M v).atN (cell m (F i) t)=k.φ ((B u).atN (cell m i t)) := by
  rw [← span_cell m F i e,a.send]

theorem step (l : cell m c s ≤ x+1) (b : x<n) :
    Qedge (out k) ((M v).atN (x+reach m d)) ((M v).atN (x+1+reach m d)) := by
  have e := a.src.path.track.edge _ b
  have t := (Exact.same_iff a.src.block (a.src.high l b) (a.src.slot b)).mp (a.rate l b)
  rw [Block.row,e.father] at t
  rw [a.point (by unfold cell at l;omega),a.at_high l]
  exact t

theorem track : Track (out k) (M v).atN (n+reach m d) := by
  refine ⟨?_⟩
  intro x l
  rcases lt_or_ge x (wall m (F c)+s) with h|h
  · rw [←a.front.addr _ h.le,←a.front.addr _ h]
    exact a.old.data.track.edge _ h
  rw [a.tail _ le_rfl,wall_shift] at h
  obtain ⟨i,rfl⟩ : ∃ i, x=i+reach m d := ⟨x-reach m d,by omega⟩
  rw [show i+reach m d+1=i+1+reach m d by omega]
  exact a.step (by unfold cell;omega) (by omega)

theorem data : Physical (out k) (M v) (n+reach m d) := by
  have b := a.src
  refine ⟨a.track,?_,?_⟩
  · rw [a.at_high b.covered]
    exact b.block.in_φ (b.high b.covered le_rfl) b.spare
  intro i p l
  rcases le_or_gt i (wall m (F c)+s) with e|e
  · rw [←a.front.row _ e,←a.front.addr _ e,a.old.data.row _ p e]
  rw [a.tail _ le_rfl,wall_shift] at e
  obtain ⟨j,rfl⟩ : ∃ j, i=j+reach m d := ⟨i-reach m d,by omega⟩
  have q : cell m c s≤j := by unfold cell;omega
  rw [a.row_high q,a.at_high q]

theorem between (l : cell m c s ≤ cell m i t) (z : t≤m+1) (e : cell m i t ≤ n) :
    cell m (F i) t ≤ n+reach m d := by
  rw [a.tail _ (after_slot l z),cell_shift];omega

theorem address (l : cell m c s ≤ cell m i t) (z : t≤m+1) :
    (M v).row (cell m (F i) t)=line (out k) (k.φ ((B u).atN (cell m i t))) := by
  rw [a.tail _ (after_slot l z),cell_shift,a.row_high l]

end Seam
end GapStudy.Station
