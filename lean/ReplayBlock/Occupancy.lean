import ReplayBlock.Edges

/-! Locate each station of a newly created later segment, either
at the copy of an old station or in the interval just after it. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
open YNext.Tower (Warp)
variable {m u v w i j r s t x y z n l : ℕ} {D : Layout m} {B : Book} {f g : Fn}

theorem locate_station (a : Warp) (x : ℕ) : ∃ i r, r≤a.inc i ∧ x=a i+r := by
  have v := (Nat.lt_succ_self x).trans_le (a.grows _)
  obtain ⟨i,r,_,e,z⟩ := a.locate v
  exact ⟨i,r,e,z⟩

theorem preceding_wall (h : i<j) : wall m (i+1) ≤ wall m j := wall_mono h

namespace Higher
variable (h : Higher D B v)
local notation "N" => (Page.stop (B v))
local notation "V" => D.cols B v
local notation "U" => D.cols B u
local notation "E" => D.dest B
local notation "Y" => out D.block
local notation "A" => E (D.level v)
local notation "L" => E (D.level u)
include h

theorem whole : top m 1≤(A).stop := by
  rw [h.here.stop _ le_rfl]
  exact h.here.path.long.trans ((scaled m V).grows _)

theorem present (l : s≤m+1) (e : cell m ((V) i) s≤(A).stop) :
    cell m i s ≤ N := by
  rw [h.here.stop _ le_rfl,←span_cell _ _ _ l] at e
  exact (scaled m V).strict.le_iff_le.mp e

theorem seenAfter (l : j < i) (e : cell m i s≤(A).stop)
    (r : j=(V) x) : wall m (x+1) ≤ N := by
  subst j
  have b := ((early l).trans (wall_lt m i s)).trans_le e
  rw [h.here.stop _ le_rfl,←span_peak] at b
  rw [wall_peak]
  exact (scaled m V).strict.lt_iff_lt.mp b

theorem restrict (d : Direct m B s u i v j f) (e : u<v) (l : cell m j s ≤ N) :
    Restricted D B u i v f :=
  restriction d.wire l fun _ a _ b => h.transmits (d.prev e _ a _ b)
    (((slot_lt (d.wire.lower a) b).trans (wall_lt ..)).le.trans l)

theorem origin (d : Direct m B (m+1) u i v j f) (l : peak m j≤N) :
    Through m E (m+1) (D.level u) ((U) i) (D.level v) ((V) j) (grow U V f) := by
  intro t e
  rcases e.eq_or_lt with rfl|e
  · exact (h.transmits d.edge l).edge
  exact (h.transmits (h.simultaneous d l t (Nat.le_of_lt_succ e))
    ((cell_mono le_rfl e.le).trans l)).edge

theorem vacant (e : wall m (j+1)≤N) (l : ((B v).row (wall m (j+1))).count≤2) :
    (V).inc j=0 := by
  have g := h.gap e
  have t : (D.block.row ((B v).atN (wall m (j+1)))).count≤2 := by
    rwa [←h.current ((by decide : 0<2).trans_le (wall_pos m _)) e]
  apply reach_cancel m
  rw [←g,YNext.Exact.thin_width h.here.block (h.high e) (h.before e) t,reach,Nat.zero_mul]

theorem previous (l : wall m (j+1)≤N) (e : 0<(V).inc j) :
    ∃ u i f, Direct m B (m+1) u i v j f := by
  have t : peak m j≤N := by rw [wall_peak] at l;omega
  rcases h.here.path.final.profile.last _ t with a|⟨u,i,f,d,_⟩
  · exact (e.ne' (h.vacant l (a.2 l))).elim
  exact ⟨u,i,f,d⟩

theorem fresh (d : Direct m B (m+1) u i v j f) (e : wall m (j+1)≤N)
    (p : 0<r) (t : r≤(V).inc j) (l : s≤m+1) :
    Direct m E s (D.level u) ((U) i+r) (D.level v) ((V) j+r) (grow U V f) := by
  have b : peak m j≤N := by rw [wall_peak] at e;omega
  exact h.additional d e (h.restrict d (d.wire.terminal rfl) b)
    (h.origin d b) p (t.trans_eq (h.last_inc d e).symm) l

theorem ordinary_new (p : s≤m) (t : cell m x s≤(A).stop) : Normal m E (D.level v) x s := by
  obtain ⟨j,r,l,rfl⟩ := locate_station (V) x
  rcases Nat.eq_zero_or_pos r with rfl|a
  · rw [Nat.add_zero] at t ⊢
    have b := h.present (p.trans (Nat.le_succ _)) t
    obtain ⟨u,i,f,d⟩ := h.here.path.final.profile.ordinary _ _ p b (.inl h.pos)
    rcases d.wire.levels.eq_or_lt with rfl|e
    · exact ⟨_,_,_,h.directH d b⟩
    exact ⟨_,_,_,h.lifted d e b (h.restrict d e b)⟩
  have e := h.seenAfter (show (V) j < (V) j+r by omega) t rfl
  obtain ⟨u,i,f,d⟩ := h.previous e (a.trans_le l)
  exact ⟨_,_,_,h.fresh d e a l (p.trans (Nat.le_succ _))⟩

#print axioms ordinary_new
end Higher
end GapStudy.Station
