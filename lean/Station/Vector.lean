import Station.Scope
import YNext.WarpFace

/-! An order map on the station indices, and the associated
pointwise map on the boundary and cells of each station. -/
namespace GapStudy.Station
open YNext.Tower (Warp)
abbrev Fn := ℕ → ℕ
variable {m n i j k l s t u v w x y z : ℕ} {f g h : Fn}

def span (m : ℕ) (f : Fn) (s : ℕ) : ℕ :=
  if s<2 then s else wall m (f ((s-2)/width m)) + (s-2)%width m

theorem span_lo (m : ℕ) (f : Fn) (h : s<2) : span m f s=s := if_pos h

@[simp] theorem span_at (m : ℕ) (f : Fn) (i : ℕ) (l : t<width m) :
    span m f (wall m i+t) = wall m (f i)+t := by
  have p := wall_pos m i
  rw [span,if_neg (by omega),show wall m i+t-2=t+i*width m by unfold wall;omega]
  rw [Nat.add_mul_div_right _ _ (show 0<width m by unfold width;omega),
    Nat.add_mul_mod_self_right,Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l,zero_add]

@[simp] theorem span_wall (m : ℕ) (f : Fn) (i : ℕ) : span m f (wall m i) = wall m (f i) :=
  span_at _ _ _ (show 0<width m by unfold width;omega)

@[simp] theorem span_cell (m : ℕ) (f : Fn) (i : ℕ) (l : s≤m+1) :
    span m f (cell m i s) = cell m (f i) s := by
  rw [cell,Nat.add_assoc,span_at _ _ _ (by unfold width;omega),cell,Nat.add_assoc]

@[simp] theorem span_top (m : ℕ) (f : Fn) (i : ℕ) : span m f (top m i)=top m (f i) :=
  span_cell _ _ _ (Nat.le_succ _)
@[simp] theorem span_peak (m : ℕ) (f : Fn) (i : ℕ) : span m f (peak m i)=peak m (f i) :=
  span_cell _ _ _ le_rfl

theorem span_comp (m : ℕ) (f g : Fn) (n : ℕ) : span m (g ∘ f) n=span m g (span m f n) := by
  rcases lt_or_ge n 2 with p|p
  · rw [span_lo _ _ p,span_lo _ _ p,span_lo _ _ p]
  obtain ⟨i,d,t,rfl⟩ := covers (m:=m) p
  rw [span_at _ _ _ t,span_at _ _ _ t,span_at _ _ _ t]
  rfl

@[simp] theorem span_id (m n : ℕ) : span m id n=n := by
  rcases lt_or_ge n 2 with p|p
  · exact span_lo _ _ p
  obtain ⟨i,d,t,rfl⟩ := covers (m:=m) p
  exact span_at _ _ _ t

theorem before_wall (e : wall m i+s < wall m j) : i<j := by
  by_contra! n
  exact (Nat.not_lt_of_ge ((wall_mono n).trans (Nat.le_add_right _ _))) e

theorem span_same (l : n < wall m i) (e : ∀ j, j < i → f j=g j) : span m f n=span m g n := by
  rcases lt_or_ge n 2 with p|p
  · rw [span_lo _ _ p,span_lo _ _ p]
  obtain ⟨a,d,t,rfl⟩ := covers (m:=m) p
  rw [span_at _ _ _ t,span_at _ _ _ t,e _ (before_wall l)]

theorem span_strict (h : StrictMono f) : StrictMono (span m f) := by
  intro x y e
  rcases lt_or_ge y 2 with p|p
  · rw [span_lo _ _ p,span_lo _ _ (e.trans p)]
    exact e
  obtain ⟨j,t,w,rfl⟩ := covers (m:=m) p
  rw [span_at _ _ _ w]
  rcases lt_or_ge x 2 with l|l
  · rw [span_lo _ _ l]
    have := wall_pos m (f j)
    omega
  obtain ⟨i,u,b,rfl⟩ := covers (m:=m) l
  rw [span_at _ _ _ b,inside b w,h.lt_iff_lt,h.injective.eq_iff]
  exact (inside b w).mp e

def scaled (m : ℕ) (f : Warp) : Warp :=
  ⟨span m f,rfl,span_strict f.strict⟩

def push (i t x : ℕ) := if x < i then x else x+t

theorem push_lt (l : j < i) : push i t j=j := if_pos l
theorem push_ge (l : i≤j) : push i t j=j+t := if_neg l.not_gt
@[simp] theorem push_at (i t : ℕ) : push i t i=i+t := push_ge le_rfl
theorem push_strict (i t : ℕ) : StrictMono (push i t) := by
  intro x y h
  unfold push
  split <;> split <;> omega

/-- Equality only matters up to and including the marked source. -/
def Agree (n : ℕ) (f g : Fn) := ∀ i, i≤n → f i=g i

theorem Agree.refl (n) (f) : Agree n f f := fun _ _ => rfl
theorem Agree.symm (e : Agree i f g) : Agree i g f := fun _ l => (e _ l).symm
theorem Agree.trans (e : Agree i f g) (t : Agree i g h) : Agree i f h :=
  fun _ l => (e _ l).trans (t _ l)

theorem Agree.span (e : Agree i f g) : Agree (peak m i) (span m f) (span m g) := by
  intro j l
  apply span_same (i:=i+1)
  · rwa [wall_peak,Nat.lt_succ_iff]
  exact fun _ l => e _ (Nat.le_of_lt_succ l)

structure Increasing (i j : ℕ) (f : Fn) : Prop where
  last : f i=j
  lt ⦃a b : ℕ⦄ : a<b → b ≤ i → f a < f b

namespace Increasing
theorem le (d : Increasing i j f) (k : u ≤ v) (h : v ≤ i) : f u ≤ f v :=
  k.eq_or_lt.elim (fun e => le_of_eq (congrArg f e)) (fun l => (d.lt l h).le)

theorem room (d : Increasing i j f) (a : u ≤ i) : f u ≤ j := (d.le a le_rfl).trans_eq d.last
theorem early (d : Increasing i j f) (a : u < i) : f u < j := (d.lt a le_rfl).trans_eq d.last
theorem trans (d : Increasing i j f) (e : Increasing j k g) :
    Increasing i k (g ∘ f) :=
  ⟨by simp [d.last,e.last],fun _ _ l h => e.lt (d.lt l h) (d.room h)⟩

theorem of_agree (d : Increasing i j f) (e : Agree i f g) : Increasing i j g :=
  ⟨(e _ le_rfl).symm.trans d.last,fun _ _ l h => by rw [←e _ (l.le.trans h),←e _ h];exact d.lt l h⟩

end Increasing
end GapStudy.Station
