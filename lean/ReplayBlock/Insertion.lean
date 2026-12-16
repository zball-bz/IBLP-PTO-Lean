import ReplayBlock.Restrictions

/-! Every inserted station inherits the entire vertical arrow family
at its ordinary and last cells. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Tower (Warp)
variable {m u v w i j r s t x y z n l : ℕ} {D : Layout m} {B : Book} {f g : Fn}
  {a b : Warp}

def displacement (m r s : ℕ) := reach m (r-1) + 2 + s

theorem station_gap (m i : ℕ) (p : 0<r) (s : ℕ) :
    cell m (i+r) s=peak m i+displacement m r s := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [cell,← Nat.add_assoc i r 1,wall_peak,
    show peak m (i+r)=peak m i+reach m r from cell_shift ..,
    displacement,Nat.succ_sub_one]
  omega

theorem gap_small (p : 0<r) (e : r≤n) (b : s≤m+1) : displacement m r s ≤ reach m n := by
  have t := Nat.mul_le_mul_right (Station.width m) e
  unfold displacement reach
  have q : r*Station.width m=(r-1)*Station.width m+Station.width m := by
    rw [←Nat.succ_mul,show (r-1).succ=r by omega]
  have y : Station.width m=m+3 := rfl
  omega

theorem growing (h : Increasing i j f) (p : slack a f b i) (t : r≤a.inc i) :
    Increasing (a i+r) (b j+r) (grow a b f) := by
  have l := grow_inc h p
  refine increasing_of_steps (by rw [grow_at t,h.last]) ?_
  intro x e
  rcases lt_or_ge x (a i) with d|d
  · exact l.lt (Nat.lt_succ_self x) d
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le d
  have u : y+1≤a.inc i := by omega
  rw [grow_at (show y≤a.inc i by omega),Nat.add_assoc,grow_at u]
  omega

namespace Higher
variable (h : Higher D B v)
local notation "N" => (Page.stop (B v))
local notation "V" => D.cols B v
local notation "U" => D.cols B u
local notation "E" => D.dest B
include h

theorem additional (d : Direct m B (m+1) u i v j f) (b : wall m (j+1)≤N)
    (p : Restricted D B u i v f)
    (root : Through m E (m+1) (D.level u) ((U) i) (D.level v) ((V) j) (grow U V f))
    (a : 0<r) (t : r≤(U).inc i) (l : s≤m+1) :
    Direct m E s (D.level u) ((U) i+r) (D.level v) ((V) j+r) (grow U V f) := by
  induction r using Nat.strong_induction_on generalizing s with
  | h r ih =>
  have e := d.wire.terminal rfl
  have src := (d.wire.vert e).2.2 rfl
  have q : Live m E s (D.level u) ((U) i+r) := by
    have v := inc_scaled (D.cols B u) m src
    rw [span_wall,← h.here.stop _ e.le] at v
    have z : (U) i+r+1 ≤ (U) (i+1) := by rw [(U).step];omega
    have w := (wall_mono z).trans_lt v
    exact ⟨by rw [wall_peak] at w;omega,fun _ => w⟩
  have c := D.level_mono e
  have line := h.middle d b p.space (gap_small a t l)
  refine ⟨⟨l,growing d.wire.inc p.space t,c.le,fun p => (c.ne p).elim,
    fun _ => ⟨?_,q⟩⟩,?_,?_⟩
  · have z := grow_base (D.cols B u) (D.cols B v) f 0
    rwa [(U).zero,d.wire.earlier e,(V).zero] at z
  · rw [Visible,if_neg c.ne,vertical,station_gap _ _ a,station_gap _ _ a]
    exact line
  intro _ x j0
  rcases lt_or_ge x ((U) i) with l|l
  · exact p.edges _ l
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le l
  have w : z<r := by omega
  rw [grow_at (w.le.trans t),d.wire.last]
  rcases Nat.eq_zero_or_pos z with rfl|b'
  · rw [Nat.add_zero,Nat.add_zero]
    exact root
  exact fun _ g => (ih z w b' (w.le.trans t) g).edge

end Higher
end GapStudy.Station
