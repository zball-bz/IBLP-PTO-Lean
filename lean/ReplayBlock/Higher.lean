import ReplayBlock.Bottom

/-! In later segments all ordinary edges are copied without gaps.
A nonzero width at a boundary is exactly the width at the boundary
on the source side of the preceding last row. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
open YNext.Tower (Warp)

structure Higher {m : ℕ} (D : Layout m) (B : Book) (v : ℕ) : Prop where
  here : Mounted D B v
  new : D.base<v
  through : ∀ u, u<v → Chart D B u

namespace Higher
variable {m u v i j s t x : ℕ} {D : Layout m} {B : Book} {f : Fn} (h : Higher D B v)
local notation "K" => D.block
local notation "N" => (Page.stop (B v))
include h

theorem pos : 0<v := Nat.zero_lt_of_lt h.new

theorem high (e : x≤N) : D.block.P ≤ (B v).atN x := h.here.height h.new le_rfl _ e

theorem before (e : x≤N) : (B v).atN x < D.block.X.length := h.here.below le_rfl e

theorem current (p : 0<x) (e : x≤N) : (B v).row x = D.block.row ((B v).atN x) :=
  h.here.path.final.path.row _ p e

theorem low_width (l : u<v) (p : 0<x) (t : x<(B u).stop) :
    YNext.width K ((B u).atN x) = (scaled m (D.cols B u)).inc (x-1) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have b := (h.here.path.before l).path.track.edge x t.le
  rw [YNext.Exact.width_eq b,Nat.succ_sub_one]
  exact ((h.through _ l).stretch le_rfl t).inner_len (Nat.lt_succ_self _)

theorem slot_quiet (l : u<v) (p : s≤m+1) (e : cell m j s < (B u).stop) :
    YNext.width K ((B u).atN (cell m j s)) = 0 := by
  rw [h.low_width l ((by decide : 0<2).trans (cell_pos ..)) e,
    show cell m j s-1=wall m j+s by unfold cell;omega]
  exact at_slot _ _ _ p

theorem header (t : x=1 ∨ x=2) :
    YNext.width K ((B v).atN x)=0 := by
  have a := h.here.path.final.profile
  have d := a.long
  rw [top_one] at d
  have j := a.later h.pos
  rcases t with rfl|rfl
  · apply YNext.Exact.thin_width h.here.block (h.high (by omega)) (h.before (by omega))
    rw [←h.current (by decide) (by omega)];exact j.header
  obtain ⟨u,l,b,e⟩ := j.base
  have o := (h.here.path.before l).profile.long
  rw [top_one] at o
  have g := h.current (by decide : 0<2) (by omega)
  rw [YNext.Exact.propagate h.here.block (h.high (by omega)) (h.before (by omega)) (by rwa [←g]),
    ←g,e,h.low_width l (by decide) (by omega),onset _ _ (by decide)]

theorem by_direct (p : Direct m B t u j v i f) (b : cell m i t≤N) :
    YNext.width K ((B v).atN (cell m i t))=YNext.width K ((B u).atN (cell m j t)) := by
  have o := p.signal
  have s : 0<cell m i t := (by decide : 0<2).trans (cell_pos ..)
  have a := h.current s b
  rw [a] at o
  have e := h.here.block.complex (h.high b) (h.before b) o.big
  rw [YNext.Exact.pivot h.here.block e,o.cut]

theorem ordinary (p : s≤m) (b : cell m i s ≤ N) : YNext.width K ((B v).atN (cell m i s))=0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨u,j,f,d⟩ := h.here.path.final.profile.ordinary i s p b (.inl h.pos)
    rw [h.by_direct d b]
    rcases d.wire.levels.eq_or_lt with rfl|l
    · exact ih j (d.wire.progress rfl) ((cell_mono (d.wire.progress rfl).le le_rfl).trans b)
    exact h.slot_quiet l d.wire.grade ((cell_mono le_rfl d.wire.grade).trans_lt (d.wire.limit l))

theorem last (b : peak m i≤N) : YNext.width K ((B v).atN (peak m i))=0 := by
  rcases h.here.path.final.profile.last _ b with p|⟨u,j,f,d,_⟩
  · apply YNext.Exact.thin_width h.here.block (h.high b) (h.before b)
    rw [←h.current (x:=peak m i) ((by decide : 0<2).trans (cell_pos ..)) b]
    exact p.1
  have l := d.wire.terminal rfl
  exact (h.by_direct d b).trans (h.slot_quiet l le_rfl (d.wire.limit l))

theorem slot (p : s≤m+1) (b : cell m i s≤N) :
    YNext.width K ((B v).atN (cell m i s))=0 := by
  rcases p.eq_or_lt with rfl|e
  · exact h.last b
  exact h.ordinary (Nat.le_of_lt_succ e) b

theorem at_boundary (l : u<v) (p : wall m (j+1)<(B u).stop) :
    YNext.width K ((B u).atN (wall m (j+1)))=reach m ((D.cols B u).inc j) := by
  have e := (by decide : 0<2).trans_le (wall_pos m (j+1))
  rw [h.low_width l e p,wall_peak,Nat.add_sub_cancel,peak_rate]

theorem propagate (d : Direct m B (m+1) u j v i f)
    (w : wall m (i+1)≤N)
    (q : 2<((B v).row (wall m (i+1))).count ∧ ((B v).row (wall m (i+1))).pivot=(B u).atN (wall m (j+1))) :
    YNext.width K ((B v).atN (wall m (i+1)))=reach m ((D.cols B u).inc j) := by
  have t := h.current ((by decide : 0<2).trans_le (wall_pos m (i+1))) w
  rw [YNext.Exact.propagate h.here.block (h.high w) (h.before w)
    (by rw [←t];exact Nat.lt_trans (by decide) q.1),←t,q.2]
  have l := d.wire.terminal rfl
  exact h.at_boundary l ((d.wire.vert l).2.2 rfl)

theorem boundary (p : wall m (i+1)≤N) :
    ∃ d, YNext.width K ((B v).atN (wall m (i+1)))=reach m d := by
  have b : peak m i≤N := by rw [wall_peak] at p;omega
  rcases h.here.path.final.profile.last i b with l|⟨v,j,f,t,_,w⟩
  · refine ⟨0,?_⟩
    rw [reach,Nat.zero_mul]
    apply YNext.Exact.thin_width h.here.block (h.high p) (h.before p)
    rw [←h.current ((by decide : 0<2).trans_le (wall_pos m _)) p]
    exact l.2 p
  exact ⟨_,h.propagate t p (w p)⟩

end Higher
end GapStudy.Station
