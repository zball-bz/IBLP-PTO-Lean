import Station.SeedPath

namespace GapStudy.Station.Seed
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.TR
open YNext
variable {m n i j t s : ℕ}

theorem base_count (l : i≤m) : (line (seed m) (slot i)).count=2 := by
  match i with
  | 0 =>
    rw [read (Nat.zero_le _) (Nat.zero_lt_of_lt (slot_low 0)) (by decide)]
    rfl
  | i+1 =>
    rw [prev_row l]
    rfl

theorem peak0 (m : ℕ) : ((book m 0).row (peak m 0)).count=2 := by
  change (line (seed m) (axis m (peak m 0))).count=2
  rw [axis_low (early (m:=m) (by decide : 0<1)).le,peak_top,top_zero]
  cases m with
  | zero => decide
  | succ m =>
    change (line (seed (m+1)) (slot m)).count=2
    exact base_count (Nat.le_succ _)

theorem wall1 (m : ℕ) : ((book m 0).row (Station.wall m 1)).count=2 := by
  change (line (seed m) (axis m (Station.wall m 1))).count=2
  rw [axis_low le_rfl,wall_at,base_count le_rfl]

theorem input (m : ℕ) : Panel m (book m) 0 (top m 1) := by
  refine ⟨le_rfl,fun _ => home m,fun l => (Nat.lt_irrefl _ l).elim,?_,?_⟩
  · intro i s l b a
    have r := a.resolve_left (Nat.lt_irrefl _)
    have v := Rise.level b
    obtain rfl : i=1 := by omega
    exact ⟨0,0,jump 0 1,Direct.across (by decide) l (flat (l.trans (Nat.le_succ _)))⟩
  intro i l
  have v := Rise.level l
  have z : i=0 := by
    rw [peak_top] at l
    by_contra! g
    have := top_mono (m:=m) (show 1 ≤ i by omega)
    omega
  subst i
  exact .inl ⟨(peak0 m).le,fun _ => (wall1 m).le⟩

theorem path (m : ℕ) : Trail m (book m) (seed m) 0 (top m 1) := by
  refine ⟨seed_path _,?_,fun _ l => (Nat.not_lt_zero _ l).elim,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  intro v e
  obtain rfl := Nat.eq_zero_of_le_zero e
  rw [endAt,if_pos rfl]
  refine ⟨input m,(track m).slice (Nat.le_succ _),?_,fun _ _ _ => rfl⟩
  exact ((track m).le (Nat.le_succ _) le_rfl).trans_eq (last m)

theorem rolls (m : ℕ) : Rolling m (book m) 0 0 1 (m+1) (seed m) := by
  refine ⟨seed_path _,?_,by decide,le_rfl,.inr ⟨rfl,rfl⟩,?_,?_,?_⟩
  · rw [floor_one];exact path m
  · have l := flat (m:=m) (t:=m+1) le_rfl
    change YNext.Band.Face (active (seed m)) _ _ _
    rw [←activeLine,←last m]
    exact l
  · rw [floor_one]
    exact ((track m).strict (Nat.lt_succ_self _) le_rfl).trans_eq (last m)
  intro t a
  exact Edge.across (by decide) (Nat.le_of_lt_succ a) (flat a.le)

theorem shift_point (b j : ℕ) : repeats 0 1 b j = j+b := by
  rw [repeats_at (Nat.zero_le _),show 1-0=1 by rfl,Nat.mul_one]

theorem init (m n : ℕ) :
    ∃ w : Position m, w.n=n ∧ IBLP.Shift.R w.X <
      IBLP.Shift.R (Fragments.point m) := by
  obtain ⟨E,b⟩ := (rolls m).repeat_all n
  have a (i) (l : i≤n) : Across m E m 0 i (i+1) := by
    have q : Across m (book m) m 0 0 1 := fun _ t => (rolls m).low _ (Nat.lt_succ_of_le t)
    have t := (b.moved i l).across q (by rw [floor_one];exact le_rfl)
    rwa [shift_point,shift_point,Nat.zero_add,Nat.add_comm 1] at t
  let r : Rack m E 0 Nat.succ n := ⟨a 0 (Nat.zero_le _),fun _ p => a _ p⟩
  have t := b.path
  rw [shift_point,Nat.add_comm 1,floor_one] at t
  exact ⟨⟨_,_,_,_,_,r,t⟩,rfl,(rolls m).strict n⟩

theorem enough (m : ℕ) :
    ∀ d, ∃ w : (Position.geo m).W, d ≤ (Position.geo m).pay w ∧
      (Position.geo m).height w < IBLP.Shift.R (Fragments.point m) := by
  intro d
  obtain ⟨w,e,s⟩ := init m d
  exact ⟨w,e.ge,s⟩

theorem upper_if (r : (Position.geo m).Restore) (t : (Position.geo m).Retreat) :
    Fragments.B ThreeSort.Arithmetic.Primitive.reading (ThreeSort.Tagged.T (m+1)) (Fragments.point m) :=
  Geometry.Local.upper
    ⟨Position.reserve m,Position.switch m,Position.batch m,r,t⟩ (enough m)

#print axioms rolls
#print axioms enough
#print axioms upper_if
end GapStudy.Station.Seed
