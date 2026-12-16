import YNext.Rules

/-! Visible indices at an incomplete final column, and the exact
addresses of old ports inside a widened column. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {a b c d e i j l m n q t u v x y z : ℕ}

namespace Plan
variable {p : Plan}

variable (p)

abbrev stop := p.span p.old p.last
abbrev atStep (R : Profile) (b : ℕ) := p.span R (p.edge b)

theorem stop_le (j : ℕ) : p.stop j≤p.old.endAt p.cap j := by
  unfold stop span
  split
  next e =>
    subst j
    have q := p.slot_right
    change p.point p.top-1≤_
    omega
  exact le_rfl

theorem root_size : p.point p.floor+1≤p.stop p.src := by
  rw [stop,p.span_left p.sl]
  exact p.slot_left

theorem lower_end {h : ℕ} (q : p.upper=false) :
    p.point h-1=B p.slot := by rw [point,if_neg (by rw [q];decide),A,Nat.add_sub_cancel]

theorem prefix_low {h : ℕ} (l : B (t+1)≤p.point h-1) :
    p.upper=true ∨ t<p.slot := by
  cases e : p.upper with
  | false => rw [p.lower_end e] at l;unfold B at l;omega
  | true => exact .inl rfl

theorem entire_low {h : ℕ} (a : t<h) (l : p.upper=true ∨ t<p.slot) :
    B (t+1)≤p.point h-1 := by
  cases e : p.upper with
  | false =>
    have f := l.resolve_left (by rw [e];decide)
    rw [p.lower_end e];unfold B;omega
  | true =>
    rw [point,if_pos e];unfold H B;omega

theorem prefix_high {h : ℕ} (z : p.upper=false → p.slot≤h)
    (l : H (h+1)+t≤p.point h-1) : p.upper=true ∧ t<p.slot := by
  cases e : p.upper with
  | false =>
    rw [p.lower_end e] at l
    have := z e
    unfold H B at l;omega
  | true =>
    rw [point,if_pos e] at l
    exact ⟨rfl,by unfold H at l;omega⟩

theorem entire_high (h : ℕ) (l : p.upper=true ∧ t<p.slot) :
    H (h+1)+t≤p.point h-1 := by
  rw [point,if_pos l.1];have := l.2;omega

theorem low_ok (a : t<p.L.height j) (l : j=p.last → p.upper=true ∨ t<p.slot) :
    B (t+1)≤p.stop j := by
  unfold stop span
  split
  next e => exact p.entire_low a (l e)
  exact bound_low (P:=p.old) a.le

theorem high_ok (a : t≤p.cap) (l : j=p.last → p.upper=true ∧ t<p.slot) :
    H (p.L.height j+1)+t≤p.stop j := by
  unfold stop span
  split
  next e => exact p.entire_high _ (l e)
  exact bound_high (P:=p.old) a

theorem stop_last : p.stop p.last=p.point p.top-1 := p.span_last _ _

theorem zero_in (b j : ℕ) : p.stretch b j 0=0 := lift_low p.seam_pos
theorem no_inc (q : p.inc b j=0) (i : ℕ) : p.stretch b j i=i := by simp [stretch,q]
theorem inc_le (h : 0<p.inc b j) : p.seam≤B (p.L.height j+1) :=
  B_le (Nat.succ_le_succ (p.cone_height (p.inc_pos h)))

theorem inert_stays (a : inert (p.L.height j) i) (b : ℕ) :
    inert (p.L.height j+p.inc b j) (p.stretch b j i) := by
  rcases Nat.eq_zero_or_pos (p.inc b j) with q|q
  · rw [p.no_inc q,q,Nat.add_zero];exact a
  have h := p.inc_le q
  unfold stretch inert seam liftAt B at *
  split <;> omega

theorem inert_rate (b : ℕ) (a : inert (p.L.height j) i) :
    more p.seam (2*p.inc b j) (i-1)=0 := by
  rcases Nat.eq_zero_or_pos (p.inc b j) with q|q
  · simp [q]
  have h := p.inc_le q
  rw [more,if_neg]
  unfold inert seam B at *
  omega

theorem through_eq : p.through (p.point p.floor)=p.point p.top := by
  cases e : p.upper with
  | false => simp [through,point,e]
  | true =>
    simp only [through,e,if_true,point]
    exact skip_top (Nat.succ_le_succ (p.big_pay e).2.le) _

variable {p}
namespace Rules
variable (r : Rules p R)
include r

theorem room (e : p.upper=false) (b : ℕ) : p.slot≤R.height (p.edge b) := by
  rw [r.end_low e]
  exact (p.small_pay e).1

theorem high_last (l : H (R.height (p.edge b)+1)+t≤p.atStep R b (p.edge b)) :
    p.upper=true ∧ t<p.slot := by
  rw [atStep,p.span_last] at l
  exact p.prefix_high (fun e => r.room e b) l

theorem endAt (j0 : j<p.last) (b : ℕ) :
    R.endAt p.cap (p.new b j)=p.stretch b j (p.old.endAt p.cap j) := by
  have h := r.height j0.le (by omega) b
  change H (R.height _+1)+p.cap=p.stretch b j (H (p.L.height j+1)+p.cap)
  rw [h,p.raised]

theorem ports (l : j≤p.last) (b : ℕ) :
    p.atStep R b (p.new b j)=p.stretch b j (p.stop j) := by
  rcases l.eq_or_lt with rfl|a
  · rw [p.last_at,atStep,p.span_last,p.stop_last]
    cases e : p.upper with
    | false => rw [p.no_inc (p.inc_off e _ _),p.lower_end e,p.lower_end e]
    | true =>
      have h := r.height (le_refl p.last) (fun _ => e) b
      rw [p.last_at] at h
      have ne := (p.big_pay e).2
      change R.height _=p.top+_ at h
      rw [h,point,if_pos e,point,if_pos e,stretch,lift_high (by unfold seam H B;omega)]
      unfold H B;omega
  have u := p.new_lt a b
  rw [p.last_at] at u
  rw [atStep,p.span_left u,stop,p.span_left a,r.endAt a]

theorem exposed (a : j<p.last) (l : t≤p.old.endAt p.cap j) :
    p.stretch b j t≤R.endAt p.cap (p.new b j) := by
  rw [r.endAt a]
  exact lift_le l

theorem source_limit (b : ℕ) :
    p.point (R.height (p.edge b))≤p.atStep R (b+1) (p.edge b) := by
  have h := r.ports p.sl.le (b+1)
  rw [p.overlap] at h
  rw [h,r.cut b,←p.keep b]
  exact lift_le (Nat.le_of_succ_le p.root_size)

end Rules
end Plan
end YNext.Band
