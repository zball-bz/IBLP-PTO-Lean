import Station.Batch

/-! The initial two columns of the actual diagram op D (m+2).
The profiles use the exact staircase computation of TR.Boundary.
The proof of the individual front and image indices follows the
corresponding calculation in YNext.Stair for the earlier seed. -/
namespace GapStudy.Station.Seed
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.TR
open YNext YNext.Band
variable {m n i j t s : ℕ} {X : Diagram}

def spine : Fn
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | i+5 => slot i

def right (m : ℕ) : Fn
  | 0 => slot m
  | i+1 => slot (m+1)+i

def axis (m i : ℕ) := if i < Station.wall m 1 then spine i else right m (i-Station.wall m 1)

@[simp] theorem first (t : i≤4) : spine i=i := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl

@[simp] theorem spine_slot (m) : spine (m+5)=slot m := rfl
theorem wall_at (m) : spine (Station.wall m 1)=slot m := by rw [wall_one];rfl

theorem axis_low (l : i≤Station.wall m 1) : axis m i=spine i := by
  rcases l.eq_or_lt with rfl|p
  · rw [axis,if_neg (Nat.lt_irrefl _),Nat.sub_self,wall_at];rfl
  exact if_pos p

theorem axis_high (m i) : axis m (Station.wall m 1+i)=right m i := by
  rw [axis,if_neg (by omega),Nat.add_sub_cancel_left]

theorem axis_source (l : i≤m+3) : axis m (Station.wall m 0+i) = spine (2+i) := by
  rw [wall_zero,axis_low (by rw [wall_one];omega)]

theorem inc (h : i≤j) : layers i <+: layers j := by
  induction h with
  | refl => exact ⟨[],List.append_nil _⟩
  | step _ ih =>
    rw [layers_next]
    exact ih.trans (List.prefix_append _ _)

theorem earlier (h : i≤m+1) : layers i <+: seed m := by rw [seed_eq];exact inc h

theorem read (h : i≤m+1) (p : 0<j) (l : j≤(layers i).length) :
    line (seed m) j = line (layers i) j := lineInitial (earlier h) l p

theorem seed_end (m) : (seed m).length=slot (m+1)+(m+1) := by
  have h := seed_len m
  rw [slot] at h
  omega

theorem entry (h : i<(trail m).length) : (trail m)[i] = spine (i+4) := by
  suffices e : ∀ m i, i<(trail m).length → (trail m)[i]?=some (spine (i+4)) from
    Option.some.inj ((List.getElem?_eq_getElem h).symm.trans (e m i h))
  intro m
  induction m with
  | zero =>
    intro i t
    obtain rfl : i=0 := by rw [trail_len] at t;omega
    rfl
  | succ n ih =>
    intro i p
    by_cases t : i<(trail n).length
    · rw [trail,List.getElem?_append_left t,ih i t]
    rw [trail,List.getElem?_append_right (Nat.le_of_not_gt t)]
    have a : i=(trail n).length := by rw [trail,List.length_append,List.length_singleton] at p;omega
    rw [a,Nat.sub_self,trail_len]
    rfl

def shape (m : ℕ) := quad 2 3 (slot m) (slot (m+1))
def lineAt (m i : ℕ) := native (slot (m+1)) (shape m) (trail m) i

theorem data (m : ℕ) : FamilyData (shape m) (slot (m+1)) (trail m) :=
  (layers_road m).data (by decide) (slot_mono m)

theorem generated (l : t≤m+1) :
    line (seed m) (slot (m+1)+t) = lineAt m t := by
  rw [seed_eq,layers_next]
  exact fam_line _ (layers_len m) _ (by rw [trail_len];exact l)

theorem count (l : t≤m+1) : (lineAt m t).count=t+2 := by
  rw [lineAt,(data m).count (by rw [trail_len];exact l)]
  change 2+t=_
  omega

theorem front (l : t≤m+1) (p : i≤t+2) : (lineAt m t).atN i = spine (2+i) := by
  let a := data m
  have b : t≤(trail m).length := by rw [trail_len];exact l
  rcases lt_or_ge i 2 with e|e
  · rw [lineAt,a.leftPoint b (show i<(shape m).count from e)]
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
  rcases (show j<t ∨ j=t by omega) with z|rfl
  · have d := a.leftNew b z
    change (lineAt m t).atN (2+j)=_ at d
    rw [d,entry,show 2+(2+j)=j+4 by omega]
  have d := a.centerAt b
  change (lineAt m j).atN (lineAt m j).count=_ at d
  rw [count l,Nat.add_comm j] at d
  rw [d]
  rcases b.eq_or_lt with rfl|h
  · rw [pathEnd,trail_len,show 2+(2+(m+1))=m+5 by omega];rfl
  rw [pathSucc h,entry,show 2+(2+j)=j+4 by omega]

theorem dest (l : t≤m+1) (p : i≤t+1) : (lineAt m t).dst i = right m i := by
  let a := data m
  have b : t≤(trail m).length := by rw [trail_len];exact l
  match i with
  | 0 => rw [lineAt,a.headAt b];rfl
  | 1 => rw [lineAt,a.rightPoint b (show 1<(shape m).count from Nat.lt_succ_self _)];rfl
  | j+2 =>
    have d := a.rightNew b (show j<t by omega)
    change (lineAt m t).dst (2+j)=_ at d
    rw [Nat.add_comm j,d,Nat.add_comm 2 j]
    change slot (m+1)+1+j=slot (m+1)+(j+1)
    omega

end GapStudy.Station.Seed
