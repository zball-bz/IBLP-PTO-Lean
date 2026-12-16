import GapBridge.FiniteWorld

/-!
Adapted from Phyrion1343/WO-PTO-Lean, revision
e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
Source modules: Anchors.
Changes: weaker starting edge, reindexed prices, and a bound
for each fixed signature. See the finite-multiples note.
-/
namespace OmegaY.PTO.Gap.Comp.Compact
open OmegaY.Keys
open Anchors (constant constant_low constant_fits constant_strict)
universe u
variable {K r n : ℕ} {X : Type u} [LinearOrder X]
  {W : OpenBands (K+1) r X} {i : ℕ} {q : Key (K+1) X} {x y b : X}
theorem below (ctrl : W.R i q x b) : ∃ z, z < x := by
  obtain ⟨g,_,small,_⟩ := W.reflect (fun _ : Fin 1 => x) 0
    (fun a b l => (l.ne (Subsingleton.elim a b)).elim) (fun _ => (W.valid ctrl).2.2) ctrl
  exact ⟨g 0,small 0⟩

theorem between (ctrl : W.R i q x b) (yx : y < x) : ∃ z, y < z ∧ z < x := by
  let f : Fin 2 → X := fun j => if j = 0 then y else x
  have h₀ : f 0 = y := rfl
  have h₁ : f 1 = x := rfl
  have mono : StrictMono f := by
    intro a z l
    have le : a = 0 := by omega
    have re : z = 1 := by omega
    rw [le,re,h₀,h₁]
    exact yx
  have bd (z : Fin 2) : f z < b :=
    (mono.monotone (show z ≤ 1 by omega)).trans_lt (W.valid ctrl).2.2
  obtain ⟨g,s,low,fix,_⟩ := W.reflect f 1 mono bd ctrl
  have e : g 0 = y := fix _ (by decide)
  exact ⟨g 1,e.symm.trans_lt (s (by decide : (0 : Fin 2) < 1)),low 1⟩

theorem unbounded_under (ctrl : W.R i q x b) : NoMaxOrder (Set.Iio x) := by
  refine ⟨fun y => ?_⟩
  obtain ⟨z,l,h⟩ := between ctrl y.property
  exact ⟨⟨z,h⟩,l⟩


structure Locations (X : Type u) [LinearOrder X] (p : X) where
  lower : ℕ → X
  middle : ℕ → X
  upper : ℕ → X
  sep : X
  lo : StrictMono lower
  mid : StrictMono middle
  hi : StrictMono upper
  prior : ∀ a b, lower a < middle b
  gap : ∀ a b, middle a < upper b
  bound : ∀ a, upper a < sep
  small : sep < p

theorem Locations.below {p} (A : Locations X p) (n : ℕ) : A.lower n < A.sep :=
  (A.prior n 0).trans ((A.gap 0 0).trans (A.bound _))

theorem locations (W : OpenBands (K+1) (r+1) X) (pos : 0<r) : Nonempty (Locations X W.p) := by
  have lower := W.initial 0 (by omega) _ (high_fits _) (.inl (by omega))
  have ctrl := W.initial 1 (by omega) _ (constant_fits K (le_refl W.p)) (.inr (constant_low K _))
  obtain ⟨g,_,_,_,_,ends⟩ := W.reflect (fun _ : Fin 1 => W.p) 0
    (fun a b h => (h.ne (Subsingleton.elim a b)).elim) (fun _ => W.lt) ctrl
  let u := g 0
  have base : W.R 0 (high (K+1) X) u W.p :=
    ends 0 (fun _ => none) 0 (.inl (Nat.zero_lt_succ _)) lower
  have l := (W.valid base).2.2
  have diagonal := W.weaken base (constant_fits K (le_refl u)) (le_high _)
  obtain ⟨d,_,_,_,_,last⟩ := W.reflect (fun _ : Fin 1 => u) 0
    (fun a b h => (h.ne (Subsingleton.elim a b)).elim) (fun _ => l) base
  let z := d 0
  have new : W.R 0 (constant K z) z u :=
    last 0 (fun _ => some 0) 0 (.inr ⟨rfl,constant_low K u⟩) diagonal
  obtain ⟨t,j⟩ := below new

  have early := W.weaken new (constant_fits K j.le) (constant_strict K j).le
  have zu := (W.valid new).2.2
  let f : Fin 2 → X := Fin.cons (α:=fun _ => X) t (fun _ => z)
  have inc : StrictMono f := by
    intro i j' lt
    have l : i=0 := by omega
    have h : j'=1 := by omega
    rw [l,h];exact j
  obtain ⟨m,inm,under,fix,_,back⟩ := W.reflect f 1 inc
    (fun i => (inc.monotone (show i≤1 by omega)).trans_lt zu) new
  let y := m 1
  have first : m 0=t := fix 0 (by decide)
  have next : W.R 0 (constant K t) y z := by
    rw [←first]
    exact back 0 (fun _ => some 0) 1 (.inr ⟨rfl,constant_strict K j⟩) early
  have yz : y<z := under 1
  letI : Nonempty (Set.Iio y) := ⟨⟨t,first.symm.trans_lt (inm (show (0:Fin 2)<1 by decide))⟩⟩
  letI := unbounded_under next
  obtain ⟨a,sa⟩ := Nat.exists_strictMono (Set.Iio y)
  letI := unbounded_under new
  let low : Set.Iio z := ⟨y,yz⟩
  obtain ⟨b,sb,startb⟩ := Nat.exists_strictMono' low
  letI := unbounded_under base
  let start : Set.Iio u := ⟨z,zu⟩
  obtain ⟨v,sv,zero⟩ := Nat.exists_strictMono' start
  refine ⟨fun n => (a n).val,fun n => (b n).val,fun n => (v n).val,u,
    fun _ _ h => sa h,fun _ _ h => sb h,fun _ _ h => sv h,?_,?_,fun n => (v n).property,l⟩
  · intro n i
    have le := sb.monotone (Nat.zero_le i)
    rw [startb] at le
    exact lt_of_lt_of_le (show (a n).val < y from (a n).property) le
  intro n i
  have le := sv.monotone (Nat.zero_le i)
  rw [zero] at le
  exact lt_of_lt_of_le (show (b n).val < z from (b n).property) le

end OmegaY.PTO.Gap.Comp.Compact
