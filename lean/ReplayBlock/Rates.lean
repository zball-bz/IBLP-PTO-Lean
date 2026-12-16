import ReplayBlock.Carry

/-! The pointwise increase of a reindexed segment can occur only
after a last cell, in multiples of the full station width. -/
namespace GapStudy.Station
open YNext.Tower (Warp)
variable {m n c i j u v x y r s d : ℕ} {a b : Warp} {f g : Fn}

@[simp] theorem scaled_apply (m : ℕ) (a : Warp) (i : ℕ) : scaled m a i=span m a i := rfl

@[simp] theorem scaled_peak (m : ℕ) (a : Warp) (i : ℕ) :
    scaled m a (peak m i)=peak m (a i) := span_peak ..

theorem wall_scale (m : ℕ) (a : Warp) (i : ℕ) :
    wall m (a (i+1)) = peak m (a i) + reach m (a.inc i)+1 := by
  rw [a.step,wall_peak,peak_shift' m (a i) (a.inc i)]
where
  peak_shift' (m i d : ℕ) : peak m (i+d)=peak m i+reach m d := cell_shift ..

@[simp] theorem peak_rate (m : ℕ) (a : Warp) (i : ℕ) :
    (scaled m a).inc (peak m i)=reach m (a.inc i) := by
  have u := (scaled m a).step (peak m i)
  rw [←wall_peak,scaled_apply,span_wall,scaled_peak,wall_scale] at u
  omega

theorem inside_rate (m : ℕ) (a : Warp) (l : j+1<width m) (i : ℕ) :
    (scaled m a).inc (wall m i+j)=0 := by
  have q := (scaled m a).step (wall m i+j)
  rw [scaled_apply,scaled_apply,Nat.add_assoc,span_at _ _ _ l,span_at _ _ _ (Nat.lt_of_succ_lt l)] at q
  omega

theorem onset (m : ℕ) (a : Warp) (p : i<2) :
    (scaled m a).inc i=0 := by
  have u := (scaled m a).step i
  rw [scaled_apply,scaled_apply,span_lo _ _ p] at u
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [span_lo _ _ (by decide)] at u;omega
  have z : span m a 2=2 := by rw [←wall_zero m,span_wall,a.zero]
  rw [z] at u;omega

theorem at_slot (m : ℕ) (a : Warp) (i : ℕ) (p : s≤m+1) :
    (scaled m a).inc (wall m i+s)=0 := inside_rate m a (by unfold width;omega) _

theorem if_grows (v : 0<(scaled m a).inc n) : ∃ i, n=peak m i ∧ 0<a.inc i := by
  have l : 2≤n := le_of_not_gt (fun h => v.ne' (onset _ _ h))
  obtain ⟨i,j,p,rfl⟩ := covers (m:=m) l
  rcases lt_or_ge (j+1) (width m) with h|h
  · exact (v.ne' (inside_rate _ _ h _)).elim
  have e : wall m i+j=peak m i := by unfold width at *; unfold peak cell;omega
  rw [e,peak_rate] at v
  refine ⟨_,e,Nat.pos_of_ne_zero (fun w => ?_)⟩
  simp [w,reach] at v

theorem span_naturality (m : ℕ) (a b : Warp) (f : Fn) (n : ℕ) :
    span m (grow a b f) (span m a n)=span m b (span m f n) := by
  rcases lt_or_ge n 2 with l|l
  · rw [span_lo _ _ l,span_lo _ _ l,span_lo _ _ l,span_lo _ _ l]
  obtain ⟨i,j,p,rfl⟩ := covers (m:=m) l
  rw [span_at _ _ _ p,span_at _ _ _ p,span_at _ _ _ p,span_at _ _ _ p,grow_base]

theorem span_in_gap (t : j≤reach m (a.inc i)) :
    span m (grow a b f) (peak m (a i)+j)=peak m (b (f i))+j := by
  rcases Nat.eq_zero_or_pos j with rfl|l
  · rw [Nat.add_zero,Nat.add_zero,span_peak,grow_base]
  obtain ⟨z,e⟩ : ∃ z, j=z+1 := ⟨j-1,by omega⟩
  subst j
  have q : 0<width m := by unfold width;omega
  have h : z / width m < a.inc i :=
    (Nat.div_lt_iff_lt_mul q).mpr t
  have r := Nat.mod_add_div' z (width m)
  have aux (x) : peak m x + (z+1)=wall m (x+(z/width m+1))+z%width m := by
    rw [←Nat.add_assoc x (z/width m) 1,wall_peak,show peak m (x+z/width m)=peak m x+reach m (z/width m) from cell_shift ..]
    unfold reach
    omega
  rw [aux,span_at _ _ _ (Nat.mod_lt z q),grow_at h,aux]

theorem span_gap (t : j≤(scaled m a).inc i) :
    span m (grow a b f) (span m a i+j) = span m b (span m f i)+j := by
  rcases Nat.eq_zero_or_pos j with rfl|l
  · rw [Nat.add_zero,Nat.add_zero,span_naturality]
  obtain ⟨z,rfl,_⟩ := if_grows (l.trans_le t)
  rw [peak_rate] at t
  rw [span_peak,span_peak,span_peak]
  exact span_in_gap t

#print axioms span_gap
end GapStudy.Station
