import ReplayBlock.Higher

namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
open YNext.Tower (Warp)
variable {m u v i j s t x : ℕ} {D : Layout m} {B : Book} {f : Fn}

theorem positive_width (m) : 0<Station.width m := by unfold Station.width;omega
theorem reach_cancel (m) {i j} (e : reach m i=reach m j) : i=j :=
  Nat.eq_of_mul_eq_mul_right (positive_width m) e

namespace Higher
variable (h : Higher D B v)
local notation "K" => D.block
local notation "N" => (Page.stop (B v))
local notation "T" => D.cols B v
local notation "E" => D.dest B
local notation "Y" => out D.block
include h

theorem gap (p : wall m (i+1)≤N) :
    YNext.width K ((B v).atN (wall m (i+1))) = reach m ((T).inc i) := by
  obtain ⟨a,l⟩ := h.boundary p
  rw [D.cols_new B h.new,rates,counts_at,extras,l,reach,Nat.mul_div_cancel _ (positive_width _)]
  rfl

theorem rate (e : x<N) :
    YNext.width K ((B v).atN (x+1))=(scaled m T).inc x := by
  rcases lt_or_ge x 2 with p|p
  · rw [h.header (by omega),onset _ _ p]
  obtain ⟨i,j,b,rfl⟩ := covers (m:=m) p
  rcases lt_or_ge (j+1) (Station.width m) with a|a
  · rw [inside_rate _ _ a,show wall m i+j+1=cell m i j by unfold cell;omega]
    exact h.slot (by unfold width at a;omega) (by unfold cell;omega)
  have u : wall m i+j=peak m i := by unfold width at *;unfold peak cell;omega
  rw [u,←wall_peak,peak_rate]
  exact h.gap (by rw [wall_peak,←u];exact e)

theorem stretched : YNext.Tower.Stretch K (scaled m T) (B v).atN (E (D.level v)).atN N := by
  have g := YNext.Tower.stretch_high (w:=scaled m T) h.here.block h.here.path.track
    (fun _ e => ⟨h.high e,h.before e⟩) (fun _ l => h.rate l)
  rw [D.dest_new B h.new,D.cols_new B h.new]
  rw [D.cols_new B h.new] at g
  let r := rates m K (B v)
  have q (x) (l : x≤span m r N) :
      ((afterPage m K (B v)).trim (afterPage m K (B v)).stop).atN x =
      (scaled m r).restore (D.block.φ ∘ (B v).atN) x := Page.at_trim _ l
  refine ⟨g.data.switch q,fun i b => ?_⟩
  exact (q _ (scaled_stop b _ _)).trans (g.mark i b)

theorem track : Track Y (E (D.level v)).atN (E (D.level v)).stop := by
  rw [h.here.stop _ le_rfl];exact h.stretched.data

theorem point (l : i≤N) :
    (E (D.level v)).atN (span m T i)=D.block.φ ((B v).atN i) := h.stretched.mark _ l

theorem group (p : i<N) (e : j≤(scaled m T).inc i) :
    (E (D.level v)).atN (span m T i+j)=D.block.φ ((B v).atN i)+j := by
  rw [D.dest_new B h.new,D.cols_new B h.new]
  rw [D.cols_new B h.new] at e
  have a : span m (rates m D.block (B v)) i+j ≤ (afterPage m K (B v)).stop := (growth e p).le
  exact (Page.at_trim _ a).trans (after_gap _ _ _ e)

theorem row (e : i≤(E (D.level v)).stop) :
    (E (D.level v)).row i=line Y ((E (D.level v)).atN i) := by
  rw [D.dest_new B h.new] at e ⊢
  change i≤(afterPage m K (B v)).stop at e
  rw [Page.row_trim _ e,Page.at_trim _ e]
  rfl

theorem posY (x : ℕ) (p : 0<x) (t : x≤(E (D.level v)).stop) :
    Site Y ((E (D.level v)).atN x) := by
  have b : (E (D.level v)).atN (E (D.level v)).stop ≤ (out D.block).length := by
    rw [h.here.stop _ le_rfl,h.point le_rfl]
    exact h.here.block.in_φ (h.high le_rfl) (h.before le_rfl)
  exact ⟨h.track.pos p t,(h.track.le t le_rfl).trans b⟩

theorem physical : Physical Y (E (D.level v)) (E (D.level v)).stop := by
  refine ⟨h.track,?_,fun _ _ l => h.row l⟩
  rw [h.here.stop _ le_rfl,h.point le_rfl]
  exact h.here.block.in_φ (h.high le_rfl) (h.before le_rfl)

#print axioms track
#print axioms group
end Higher
end GapStudy.Station
