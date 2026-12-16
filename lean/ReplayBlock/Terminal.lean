import ReplayBlock.Height

/-! Every active last row controls exactly the gap at its next
boundary. This holds for any direct representation of that row.
It does not require choosing the original declaration uniquely. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
open YNext.Tower (Warp)
variable {m u v i j s t x n : ℕ} {D : Layout m} {B : Book} {f : Fn} {a b : Warp}

theorem peak_before (l : peak m i<cell m j s) (p : s≤m+1) : i<j := by
  by_contra! b
  exact l.not_ge (cell_mono b p)

theorem slack_scale (d : slack a f b i) (e : x<cell m i s) (p : s≤m+1) :
    (scaled m a).inc x≤(scaled m b).inc (span m f x) := by
  rcases Nat.eq_zero_or_pos ((scaled m a).inc x) with q|q
  · rw [q];exact Nat.zero_le _
  obtain ⟨j,rfl,r⟩ := if_grows q
  rw [peak_rate,span_peak,peak_rate]
  exact Nat.mul_le_mul_right _ (d _ (peak_before e p))

namespace Higher
variable (h : Higher D B v)
local notation "K" => D.block
local notation "N" => (Page.stop (B v))
local notation "V" => D.cols B v
include h

theorem amount (r : Direct m B t u i v j f) (l : u<v) (e : cell m j t ≤ N) :
    ((B v).row (cell m j t)).count=cell m i t + 1 := by
  have a : 0<cell m j t := (by decide : 0<2).trans (cell_pos ..)
  have q := h.current a e
  have z := r.up l
  unfold vertical at z
  rw [q] at z ⊢
  exact amt (YNext.Exact.original h.here.block (h.high e) (h.before e)) z

theorem last_link (r : Direct m B (m+1) u i v j f) (b : wall m (j+1)≤N) :
    2<((B v).row (wall m (j+1))).count ∧
    ((B v).row (wall m (j+1))).pivot=(B u).atN (wall m (i+1)) := by
  have e : peak m j<N := by rwa [wall_peak] at b
  rcases h.here.path.final.profile.last _ e.le with d|⟨a,y,t,r',_,w⟩
  · have z := h.amount r (r.wire.terminal rfl) e.le
    have p : 2<cell m i (m+1) := cell_pos ..
    change ((B v).row (peak m j)).count=peak m i+1 at z
    exact False.elim ((z.symm.trans_le d.1).not_gt (Nat.lt_succ_of_lt p))
  have l := r'.signal.next.symm.trans r.signal.next
  change (B a).atN (peak m y+1)=(B u).atN (peak m i+1) at l
  rw [←wall_peak,←wall_peak] at l
  exact ⟨(w b).1,(w b).2.trans l⟩

theorem last_inc (r : Direct m B (m+1) u i v j f) (b : wall m (j+1)≤N) :
    (D.cols B u).inc i=(V).inc j :=
  reach_cancel m ((h.propagate r b (h.last_link r b)).symm.trans (h.gap b))

theorem base_row (e : i≤N) :
    (D.dest B (D.level v)).row (span m V i)=line (out K) (D.block.φ ((B v).atN i)) := by
  rw [h.row (by rw [h.here.stop _ le_rfl];exact scaled_stop e _ _),h.point e]

theorem shifted (e : s≤m+1) (l : cell m i s≤N) :
    cell m ((V) i) s ≤ (D.dest B (D.level v)).stop := by
  rw [h.here.stop _ le_rfl,←span_cell _ _ _ e]
  exact scaled_stop l _ _

theorem slot_row (e : s≤m+1) (l : cell m i s≤N) :
    (D.dest B (D.level v)).row (cell m ((V) i) s)=
      line (out K) (D.block.φ ((B v).atN (cell m i s))) := by
  rw [←span_cell _ _ _ e,h.base_row l]

theorem directH (a : Direct m B s v i v j f) (p : cell m j s≤N) :
    Direct m (D.dest B) s (D.level v) ((V) i) (D.level v) ((V) j)
      (jump ((V) i) ((V) j)) := by
  have g := a.wire.grade
  have c := a.wire.progress rfl
  have d := (a.wire.horiz rfl).2.1
  have t := a.flat
  unfold horizontal at t
  rw [h.current ((by decide : 0<2).trans (cell_pos ..)) p] at t
  apply Direct.across ((V).lt c) d
  rw [horizontal,h.slot_row g p]
  apply keep_face h.here.block (h.high p) (h.before p) t (congrArg _ (cell_plus ..))
  · apply TrackAt h.track
    rw [Nat.add_assoc,cell_plus]
    exact (increasing_cells ((V).lt c) (Nat.succ_le_succ d)).le.trans (h.shifted g p)
  · intro x l
    have b : wall m i+x < wall m j := by
      have := early (m:=m) c
      unfold peak cell at this;omega
    have q := h.point ((b.trans (wall_lt ..)).le.trans p)
    rwa [span_at _ _ _ (by unfold Station.width;omega)] at q
  intro x l
  have q := h.point (show wall m j+x≤N from
    (Nat.add_le_add_left l _).trans ((cell_plus m j s).trans_le p))
  rwa [span_at _ _ _ (by unfold Station.width;omega)] at q

#print axioms last_inc
#print axioms directH
end Higher
end GapStudy.Station
