import YNext.Plan

/-! The infinite copy template needs to be visible only up to the
active location at each successive cut. These rules concern solely
the height and two parent functions of 1-Y. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {a b c d e i j l m n q t u v x y z : ℕ}

namespace Plan
variable {p : Plan}


structure Rules (p : Plan) (R : Profile) : Prop where
  height : ∀ {j}, j≤p.last → (j=p.last → p.upper=true) → ∀ b,
    R.height (p.new b j)=p.L.height j+p.inc b j
  low0 : ∀ {j t}, j≤p.last → (j=p.last → p.upper=true ∨ t<p.slot) →
    R.low t j=p.old.low t j
  high0 : ∀ {j t}, j≤p.last → (j=p.last → p.upper=true ∧ t<p.slot) →
    R.high t j=p.old.high t j
  low : ∀ {j t}, p.src≤j → j≤p.last →
    (j=p.src → p.upper=false ∧ p.slot≤t) →
    (j=p.last → p.upper=true ∨ t<p.slot) → ∀ b,
    R.low t (p.new b j)=(p.old.low (p.back b j t) j).map (p.new b)
  high : ∀ {j t}, p.src≤j → j≤p.last →
    (j=p.src → p.upper=true → p.slot≤t) →
    (j=p.last → p.upper=true ∧ t<p.slot) → ∀ b,
    R.high t (p.new b j)=(p.old.high t j).map (p.new b)

variable (p)

theorem support (e : p.old.high t j=some i) :
    p.L.rootAt (p.L.height i) j=i ∧ p.L.height i<p.L.height j :=
  p.nested (t:=t) e

theorem parallel (e : p.old.low t j=some i) (a : p.floor≤t) (b : ℕ) :
    p.inc b i=p.inc b j := by
  have g := p.L.nested_roots (c:=j) (p:=i) a e
  simp only [inc,cone,g]

theorem paired (e : p.old.high t j=some i) (b : ℕ) :
    Together (p.L.height i+1) (p.L.height j+1) (p.floor+1) (p.inc b i) (p.inc b j) := by
  obtain ⟨eq,lt⟩ := p.support e
  have same (le : p.floor≤p.L.height i) : p.inc b i=p.inc b j := by
    have v := p.L.rootAt_rootAt le j
    rw [eq] at v
    simp only [inc,cone,v]
  refine ⟨Nat.succ_lt_succ lt,?_,?_⟩
  · intro q
    have r := p.cone_height (p.inc_pos q)
    exact ⟨Nat.succ_le_succ r,(same r).symm⟩
  intro g l
  have u := p.cone_height (p.inc_pos g)
  have w : p.L.height i<p.floor :=
    lt_of_not_ge (fun z => g.ne' ((same z).symm.trans l))
  exact ⟨Nat.succ_lt_succ w,Nat.succ_le_succ u⟩

theorem seam_pos : 0<p.seam := B_pos _

theorem back_eq (l : p.inc b j=0) (t : ℕ) : p.back b j t=t := by
  rw [back,l];split <;> omega
theorem back_bounds (b j t : ℕ) : p.back b j t ≤ t ∧
    (p.back b j t<p.floor → p.back b j t=t) ∧
    (p.back b j t=p.floor → p.floor≤t ∧ t≤p.floor+p.inc b j) ∧
    (p.floor<p.back b j t → t=p.back b j t+p.inc b j) := by
  rw [back];split <;> omega

theorem raised (b j t : ℕ) :
    p.stretch b j (H (p.L.height j+1)+t)=H (p.L.height j+p.inc b j+1)+t := by
  rcases Nat.eq_zero_or_pos (p.inc b j) with w|w
  · simp [stretch,w]
  have q := p.cone_height (p.inc_pos w)
  rw [stretch,lift_high (by unfold seam H B;omega)]
  unfold H B;omega

theorem incoming (b : ℕ) (i : ℕ) :
    p.stretch b p.last (p.through i)=p.stretch (b+1) p.src i := by
  cases e : p.upper with
  | false =>
    simp only [through,e,Bool.false_eq_true,if_false,id_eq,stretch,p.inc_off e]
  | true =>
    have q := p.inc_step e b
    have h := (p.big_pay e).2
    rw [through,if_pos e,stretch,stretch]
    unfold seam skip liftAt B
    split_ifs <;> omega

theorem keep (b : ℕ) :
    p.stretch (b+1) p.src (p.point p.floor)=p.point p.floor+2*p.inc (b+1) p.src := by
  cases e : p.upper with
  | false => simp [stretch,p.inc_off e]
  | true =>
    rw [stretch,lift_high]
    rw [point,if_pos e]
    unfold seam H;omega

theorem pred_keep (b : ℕ) :
    p.stretch (b+1) p.src (p.point p.floor-1)=p.point p.floor+2*p.inc (b+1) p.src-1 := by
  cases e : p.upper with
  | false => simp [stretch,p.inc_off e]
  | true =>
    rw [point,if_pos e,stretch,lift_high (by unfold seam H;omega)]
    unfold H;omega

variable {p}
namespace Rules
variable (r : Rules p R)
include r

theorem before (a : j<p.last) : R.height j=p.L.height j := by
  have g := r.height a.le (by omega) 0
  rwa [p.initial,p.inc_zero,Nat.add_zero] at g

theorem end_low (e : p.upper=false) (b : ℕ) :
    R.height (p.edge b)=p.floor := by
  rw [←p.overlap,r.height p.sl.le (by have:=p.sl;omega),p.inc_off e,Nat.add_zero]

theorem cut (b : ℕ) :
    p.point (R.height (p.edge b))=p.point p.floor+2*p.inc (b+1) p.src := by
  rw [←p.overlap,r.height p.sl.le (by have:=p.sl;omega)]
  cases e : p.upper with
  | false => simp [point,e,p.inc_off e]
  | true =>
    rw [point,point,if_pos e,if_pos e]
    unfold H B floor;omega

theorem boundary (b : ℕ) : p.span R (p.edge b) (p.edge b)=p.point p.floor+2*p.inc (b+1) p.src-1 :=
  (p.span_last R _).trans (congrArg (·-1) (r.cut b))

theorem same (l : j<p.last) :
    R.endAt p.cap j=p.old.endAt p.cap j := by
  rw [Profile.endAt,r.before l];rfl

theorem first (j : ℕ) (l : j≤p.last) :
    p.span R (p.edge 0) j=p.span p.old p.last j := by
  rw [p.edge_0]
  unfold span
  split
  next u =>
    subst j
    cases e : p.upper with
    | false => simp [point,e]
    | true =>
      have g := r.height (le_refl p.last) (fun _ => e) 0
      rw [p.initial,p.inc_zero,Nat.add_zero] at g
      rw [g];rfl
  next neq =>
    -- Only positions before the last column are observable.
    exact r.same (by omega)

end Rules
end Plan
end YNext.Band
