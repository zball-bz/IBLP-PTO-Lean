import ReplayBlock.Occupancy

namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
open YNext.Tower (Warp)
variable {m u v w i j r s t x y z n l : ℕ} {D : Layout m} {B : Book} {f g : Fn} {a b : Warp}

theorem next_mark (a : Warp) (m j : ℕ) :
    wall m (a j+a.inc j+1)=span m a (wall m (j+1)) := by
  rw [span_wall,←a.step]

theorem new_wall (m i l : ℕ) :
    wall m (i+l+1)=peak m i+(reach m l+1) := by
  rw [wall_peak,show peak m (i+l)=peak m i+reach m l from cell_shift ..,Nat.add_assoc]

theorem offset_lt (l : r<x) (m) : reach m r+1≤reach m x :=
  Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_right l (positive_width m))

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

theorem at_wall (d : Direct m B (m+1) u i v j f) (e : wall m (j+1)≤N) :
    2<((A).row (span m V (wall m (j+1)))).count ∧
    ((A).row (span m V (wall m (j+1)))).pivot=
      (L).atN (span m U (wall m (i+1))) := by
  obtain ⟨l,z⟩ := h.last_link d e
  have o := d.wire.terminal rfl
  have x := (d.wire.vert o).2.2 rfl
  have y := h.current ((by decide : 0<2).trans_le (wall_pos m _)) e
  rw [h.base_row e]
  refine ⟨forward_count h.here.block (h.high e) (h.before e) (by rwa [←y]),?_⟩
  rw [YNext.Exact.forward_pivot h.here.block (h.high e) (h.before e),←y,z]
  exact ((h.through _ o).atN le_rfl _ x.le (fun _ => x)).symm

theorem linked (d : Direct m B (m+1) u i v j f) (e : wall m (j+1)≤N)
    (t : r≤(V).inc j) (b : wall m ((V) j+r+1) ≤ (A).stop) :
    2<((A).row (wall m ((V) j+r+1))).count ∧
    ((A).row (wall m ((V) j+r+1))).pivot=(L).atN (wall m ((U) i+r+1)) := by
  have a := h.last_inc d e
  rcases t.eq_or_lt with rfl|t
  · rw [next_mark,←a,next_mark]
    exact h.at_wall d e
  have r0 := d.wire.terminal rfl
  have p := h.restrict d r0 (show peak m j≤N by rw [wall_peak] at e;omega)
  have z := h.middle d e p.space (offset_lt (t.trans_eq a.symm) m)
  rw [←new_wall,←new_wall] at z
  refine ⟨?_,z.pivot⟩
  have q := Regular.of_path h.here.block.out_std
    (h.posY _ ((by decide : 0<2).trans_le (wall_pos ..)) b)
  rw [←h.row b] at q
  rw [amt q z]
  exact Nat.lt_succ_of_le (wall_pos ..)

theorem final_new (p : peak m x≤(A).stop) : Last m E (D.level v) x (A).stop := by
  obtain ⟨j,r,t,rfl⟩ := locate_station (V) x
  rcases Nat.eq_zero_or_pos r with rfl|l
  · rw [Nat.add_zero] at p ⊢
    have d : peak m j≤N := h.present le_rfl p
    rcases h.here.path.final.profile.last _ d with a|⟨u,i,f,d',_⟩
    · left
      constructor
      · have y := h.base_row d
        rw [span_peak] at y
        rw [y]
        apply YNext.Exact.forward_thin h.here.block (h.high d) (h.before d)
        rw [←h.current (x:=peak m j) ((by decide : 0<2).trans (cell_pos ..)) d]
        exact a.1
      intro b
      have z : wall m (j+1)≤N := by
        have e := (show peak m ((V) j) < (A).stop by rw [wall_peak] at b; exact b)
        rw [h.here.stop _ le_rfl,←span_peak] at e
        rw [wall_peak]
        exact (scaled m V).strict.lt_iff_lt.mp e
      have y := h.vacant z (a.2 z)
      have c := h.base_row z
      rw [span_wall,(V).step,y,Nat.add_zero] at c
      rw [c]
      apply YNext.Exact.forward_thin h.here.block (h.high z) (h.before z)
      rw [←h.current ((by decide : 0<2).trans_le (wall_pos m _)) z]
      exact a.2 z
    have t := h.lifted d' (d'.wire.terminal rfl) d
      (h.restrict d' (d'.wire.terminal rfl) d)
    refine .inr ⟨_,_,_,t,(h.origin d' d).low (Nat.le_succ _),?_⟩
    intro b
    have z : wall m (j+1)≤N := by
      have e := (show peak m ((V) j) < (A).stop by rw [wall_peak] at b;exact b)
      rw [h.here.stop _ le_rfl,←span_peak] at e
      rw [wall_peak]
      exact (scaled m V).strict.lt_iff_lt.mp e
    have v := h.linked (r:=0) d' z (Nat.zero_le _)
    simp only [Nat.add_zero] at v
    exact v b
  have e := h.seenAfter (s:=m+1) (x:=j) (i:=(V) j+r) (show (V) j < (V) j+r by omega) p rfl
  obtain ⟨u,i,f,d⟩ := h.previous e (l.trans_le t)
  exact .inr ⟨_,_,_,h.fresh d e l t le_rfl,
    fun _ q => (h.fresh d e l t (q.trans (Nat.le_succ _))).edge,
    h.linked d e t⟩

#print axioms final_new
end Higher
end GapStudy.Station
