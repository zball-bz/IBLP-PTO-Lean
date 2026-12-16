import Stamps.Bound
import IBLPShift.Ranks

/-! Point offsets inside a segment. The two leading positions are
the base and the header. A whole station consists of the boundary,
m+1 ordinary positions and the last position. -/
namespace GapStudy.Station
variable {m i j n s t : ℕ}

def width (m : ℕ) := m+3
def wall (m i : ℕ) := 2 + i * width m
def cell (m i s : ℕ) := wall m i + 1 + s
def top (m i : ℕ) := cell m i m
def peak (m i : ℕ) := cell m i (m+1)

@[simp] theorem wall_zero (m : ℕ) : wall m 0=2 := by simp [wall]
@[simp] theorem wall_add (m i j : ℕ) : wall m (i+j)=wall m i+j*width m := by
  simp only [wall,Nat.add_mul,Nat.add_assoc]
@[simp] theorem wall_next (m i : ℕ) : wall m (i+1)=wall m i+width m := by rw [wall_add,Nat.one_mul]

theorem wall_strict (m : ℕ) : StrictMono (wall m) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [wall_next,width]
  omega

theorem wall_mono (l : i ≤ j) : wall m i ≤ wall m j := (wall_strict _).monotone l

theorem wall_pos (m i : ℕ) : 2 ≤ wall m i := by
  unfold wall;omega

@[simp] theorem peak_top (m i : ℕ) : peak m i = top m i+1 := rfl
@[simp] theorem wall_peak (m i : ℕ) : wall m (i+1) = peak m i+1 := by
  rw [wall_next,width,peak_top,top,cell]
  omega
theorem wall_top (m i : ℕ) : wall m (i+1) = top m i+2 := wall_peak _ _

theorem cell_next (m i s : ℕ) : cell m i (s+1) = cell m i s + 1 := rfl

theorem cell_pos (m i s : ℕ) : 2 < cell m i s := by
  have := wall_pos m i
  unfold cell;omega

theorem wall_lt (m i s : ℕ) : wall m i < cell m i s := by unfold cell;omega

theorem cell_mono (l : i ≤ j) (h : s ≤ t) : cell m i s ≤ cell m j t := by
  have := wall_mono (m:=m) l
  unfold cell;omega

theorem top_strict (m : ℕ) : StrictMono (top m) := by
  intro i j e
  have := wall_strict m e
  unfold top cell;omega

theorem top_mono (l : i ≤ j) : top m i ≤ top m j := (top_strict _).monotone l

theorem early (h : i < j) : peak m i < wall m j := by
  have t := wall_mono (m:=m) (show i+1 ≤ j from h)
  rw [wall_peak] at t
  exact t

theorem slot_lt (h : i < j) (l : s ≤ m+1) : cell m i s < wall m j :=
  (cell_mono le_rfl l).trans_lt (early h)

theorem early_top (h : i < j) (m : ℕ) : top m i+1 < top m j :=
  (early h).trans (wall_lt ..)

theorem covers {n : ℕ} (h : 2 ≤ n) :
    ∃ i, ∃ d, d < width m ∧ n=wall m i+d := by
  let d := n-2
  have p : 0<width m := by unfold width;omega
  have v := Nat.mod_add_div d (width m)
  rw [Nat.mul_comm (width m)] at v
  exact ⟨d/width m,d%width m,Nat.mod_lt _ p,by unfold wall;unfold d at *;omega⟩

theorem inside {r q : ℕ} (l : r < width m) (h : q < width m) :
    wall m i+r < wall m j+q ↔ i<j ∨ i=j ∧ r<q := by
  rcases lt_trichotomy i j with e|rfl|e
  · have a := wall_mono (m:=m) (show i+1 ≤ j from e)
    rw [wall_next] at a
    omega
  · omega
  have a := wall_mono (m:=m) (show j+1 ≤ i from e)
  rw [wall_next] at a
  omega

theorem address_inj {r q : ℕ} (l : r < width m) (h : q < width m)
    (e : wall m i+r = wall m j+q) : i=j ∧ r=q := by
  have a := inside (i:=i) (j:=j) l h
  have b := inside (i:=j) (j:=i) h l
  omega

end GapStudy.Station
